"""Render the types of selected theorems from a built BJ2026 environment."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
# The same result may give more than one formula. One theorem can prove
# several numbered statements, as with the two inequalities in Section 3.
PRINCIPAL = {
    "r21": "poissonRosenthalAt",
    "r22": "largeJumpWhite",
    "r23": "detMomentIff detMomentCases detMomentNonzero",
    "r24": "SpectralPair.test schwartzConvolution",
    "r25": "indicatorConvolution",
    "r26": "spacetimeTest",
    "r31": "coloredDensity integralTransfer CellDomain.integralAt_eq",
    "r32": "distribution_process",
    "r33": "distribution_moments",
    "r34": "distribution_moments",
    "r41": "green_convolution_bound riesz_convolution_lp bessel_convolution_lp riesz_convolution_transpose bessel_convolution_transpose signed_heat_counterexample",
    "r51": "HypothesisB.mild",
    "r52": "shiftNoiseLaw",
    "r53": "MildOn.stationary SpatialLawOn.lyapunov",
    "r54": "MildOn.moment",
    "r55": "distribution_young",
    "r56": "HypothesisB.upper",
    "r61": "FundamentalModel.lower zero_initial_counterexample",
    "r62": "MildOn.nonlinearWeak",
    "r71": "MalliavinDomain.hasSum_section MalliavinDomain.norm derivative_domain_iff derivative_dense MalliavinDomain.core skorohod_iff_partial divergenceDomainPoisson Skorohod.series",
    "r72": "basisPaths_exists BasisPaths.filtration_iff divergenceIto_ofWhite",
    "r73": "FundamentalModel.expansion Picard.chaos_truncation Picard.derivative_truncation",
    "r74": "FundamentalModel.angular_second FundamentalModel.angular_laplace",
    "r75": "FundamentalModel.andersonPositive",
    "r76": "MildOn.andersonWeak",
    "r77": "GaussianOn.exponent GaussianOn.null_rate",
    "r78": "MildOn.gaussian_comparison MildOn.levy_exponent MildOn.null_rate",
    "r79": "GaussianOn.riesz_limit",
    "r710": "MildOn.riesz_limit",
    "ra1": "fourierL2OfDistrib WeakTransform.energy",
    "ra2": "predictableProd",
}

PRELUDE = """import BJ2026
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise BJ2026
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option pp.proofs true
"""


def read_types(names):
    """One command per declaration, keyed by source line rather than output order."""
    first = PRELUDE.count("\n") + 1
    line_names = dict(enumerate(names, first))
    program = PRELUDE + "".join(f"#check {name}\n" for name in names)
    proc = subprocess.run(["lake", "env", "lean", "--stdin", "--json", "-Dformat.width=100"],
                          cwd=ROOT, text=True, input=program, stdout=subprocess.PIPE)
    if proc.returncode:
        raise SystemExit(proc.stdout or "Cannot read types. Run lake build first.")
    result = {}
    for raw in proc.stdout.splitlines():
        msg = json.loads(raw)
        if msg["severity"] != "information":
            raise SystemExit(msg["data"])
        name = line_names[msg["pos"]["line"]]
        data = msg["data"].rstrip()
        if data.split(maxsplit=1)[0].split(".{")[0] != name or name in result:
            raise SystemExit(f"Unexpected Lean output for {name}\n{data}")
        result[name] = data
    if set(result) != set(names):
        raise SystemExit(f"Types missing from Lean output: {sorted(set(names) - result.keys())}")
    return result


def render():
    index = json.loads((ROOT / "BJ2026-map.json").read_text())
    coverage = json.loads((ROOT / "BJ2026-lean.json").read_text())
    targets = [e for e in index["entries"] if "declarations" in e]
    by_id = {e["id"]: e for e in coverage["entries"]}
    if len(targets) != 31 or {e["id"] for e in targets} != set(PRINCIPAL):
        raise SystemExit("Mismatch between Appendix C and the list of results")
    names = {}
    for e in targets:
        key = e["id"]
        assert e["declarations"] == ["BJ2026." + n for n in PRINCIPAL[key].split()]
        refs = {r["name"]: r for r in by_id[key]["references"]}
        for short in PRINCIPAL[key].split():
            name = "BJ2026." + short
            if name not in refs:
                raise SystemExit(f"Missing {name} from the coverage for {key}")
            names[name] = refs[name]
    types = read_types(names)
    lines = [
        "# Statements checked by Lean",
        "",
        f"These {len(types)} types accompany the 31 numbered results in the "
        "[manuscript](output/pdf/BJ2026.pdf). Each block gives the output of "
        "§#check§ in the compiled project. The heading links to the text in the notes. "
        "Appendix C gives the source file and line of each declaration. "
        "Each declaration links to its proof.",
        "",
        "Read the variables and hypotheses before the conclusion. An assumption such as §ξ.White§ describes "
        "the given noise. [§SpatialA2§](BJ2026/SpatialCases.lean) admits ordinary kernels "
        "and the factorwise hypothesis in Example 7. §MildOn§ refers to a solution at nonnegative times. "
        "§=ᵐ[P]§ denotes equality almost everywhere for the measure §P§. "
        "For a statement with several components, the [coverage table](FORMALIZATION.md) "
        "lists the additional declarations. The [equation index](EQUATIONS.md) covers "
        "the intermediate formulas.",
        "",
    ]
    headings = {}
    for e in targets:
        key = e["id"]
        label = by_id[key]["label"]
        headings[key] = f"{label}. {e['title']}"
        lines.append(f"- [{headings[key]}](#{key})")
    seen = {}
    for e in targets:
        key = e["id"]
        dest = f"output/pdf/BJ2026.pdf#page={e['notes_pdf_page']}"
        table = f"output/pdf/BJ2026.pdf#page={e['table_pdf_page']}"
        lines.extend(["", f'<a id="{key}"></a>', "", f"## [{headings[key]}]({dest})", "",
                      f"Journal p. {e['journal_page']} · [Appendix C, p. {e['table_page']}]({table}) "
                      f"· [Manuscript source](BJ2026.tex#L{e['latex_line']})", "",
                      by_id[key]["scope"]])
        if key == "r71":
            lines.extend(["", "**Measurability in the criterion.** "
                "Lean leaves the σ-field implicit when it prints §divergenceDomainPoisson§. "
                "The [source hypothesis](BJ2026/PoissonSpace.lean#L110) is "
                "§AEStronglyMeasurable[noiseFieldSigma ξ] V (P.prod ξ.intensity)§. "
                "The [σ-field](BJ2026/PoissonSpace.lean#L25) is generated by the "
                "Poisson measure and the mark variable, with equality up to null sets."])
        for short in PRINCIPAL[key].split():
            name = "BJ2026." + short
            ref = names[name]
            if name in seen:
                other = seen[name]
                lines += ["", f"The same declaration proves both inequalities. "
                           f"See [§{short}§ under {by_id[other]['label']}](#{other})."]
                continue
            seen[name] = key
            lines.extend(["", f"[§{short}§]({ref['file']}#L{ref['line']})", "",
                          "§§§lean", types[name], "§§§"])
    return ("\n".join(lines) + "\n").replace("§", chr(96)), len(types)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate STATEMENTS.md")
    args = parser.parse_args()
    expected, count = render()
    path = ROOT / "STATEMENTS.md"
    if args.write:
        path.write_text(expected)
    if not path.is_file() or path.read_text() != expected:
        raise SystemExit("STATEMENTS.md is stale. Run python3 check_statements.py --write")
    print(f"Checked {count} compiled types for the 31 numbered results.")


if __name__ == "__main__":
    main()
