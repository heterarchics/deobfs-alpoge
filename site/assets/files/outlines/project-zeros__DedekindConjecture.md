# project-zeros — DedekindConjecture (refined)


## Statement (plain)

Dedekind's conjecture, as formalized here, is the conjunction `Statement := Quotient ∧ Compositum` of two assertions about the Dedekind zeta function `dedekindZeta`.

(Quotient) For every pair of number fields `k ⊆ K` (i.e. `[Algebra k K]`), there exists a differentiable function `g : ℂ → ℂ` such that for every `s` with `1 < s.re`, `g s * dedekindZeta k s = dedekindZeta K s`.

(Compositum) For every pair of number fields `K, M` inside `AlgebraicClosure ℚ` (with `K ⊔ M` and `K ⊓ M` also number fields), there exists a differentiable `g : ℂ → ℂ` such that for every `s` with `1 < s.re`, `g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s`.

## Definitions

- `DedekindConjecture.Quotient` — **Quotient property**: For any number-field extension k ⊆ K, some differentiable g : ℂ → ℂ satisfies g(s)·ζ_k(s) = ζ_K(s) for Re(s) > 1.
- `DedekindConjecture.Compositum` — **Compositum property**: For number fields K, M in a fixed algebraic closure, some differentiable g satisfies g(s)·(ζ_K(s)ζ_M(s)) = ζ_{K∨M}(s)ζ_{K∧M}(s) for Re(s) > 1.
- `DedekindConjecture.Statement` — **Dedekind conjecture (conjunction)**: The conjunction Quotient ∧ Compositum; this is the public theorem being reconstructed.
- `w920300.w552363` — **dedekind_zeta_ratio_meromorphic_w552363**: For any number field extension L/K, the ratio ζ_L(s)/ζ_K(s) extends to a differentiable function on Re(s)>1. Same content as Quotient but with the equality oriented the other way.
- `w920300.w158968` — **dedekind_zeta_lattice_identity_w158968**: For intermediate fields K₁,K₂ of a number field M, ζ_{K₁∨K₂}·ζ_{K₁∧K₂} equals a differentiable function times ζ_{K₁}·ζ_{K₂}. Same content as Compositum, opposite orientation.
- `w920300.w165825` — **galois_rep_L_function_property_w165825**: Every complex representation of the Galois group of a finite Galois extension of number fields satisfies the automorphic L-function existence property. This is the analytic engine: for every Artin representation, local factors exist and the global Euler product converges to a meromorphic function with a pole of order dim(invariants) at s=1.
- `w920300.w015809` — **automorphic_L_function_existence**: For every place v, local factors exist, and their Euler product converges to a meromorphic function f(s) with a pole of order equal to the invariant subspace dimension at s=1.
- `w920300.w969198` — **local_factor_frobenius_data**: There exists a prime Q over v, a Galois element σ satisfying the Frobenius congruence, and an endomorphism A on the inertia-invariant subspace whose characteristic polynomial gives P. Encapsulates the local Frobenius data defining the local L-factor at a place.
- `w883580.Field.v690086.w568843` — **field_arithmetic_degree_condition**: Structure asserting existence of an arithmetic object with certain degree properties, bounded degree by 2000, plus base-change and auxiliary conditions. Bundles hypotheses on a number field needed for a main theorem.
- `w920300.w850815` — **main_sieve_bound_statement**: A complex Prop asserting existence of constants c₁, C and parameters giving a lower bound on a sieve sum, with an upper bound on a weighted error term involving log q. Central sieve estimate statement with polynomial-size parameters and error control.
- `w920300.w620515.w898837` — **fixing_subgroup_of_intermediate_field**: Defines the subgroup of Gal(M/ℚ) that fixes the image of an intermediate field K pointwise. The Galois subgroup fixing an intermediate field element-wise.
- `w920300.w258296` — **L_function_series**: Defines the Artin L-function L(s, φ) as a tsum over all height-one spectrum elements of the individual terms. The full Artin L-function expressed as an infinite series over primes.
- `w920300.w682963` — **rep_character_value**: Defines the character of a representation ρ of Gal(L/K) on a complex vector space V as the trace of ρ(g). Computes the character value of a Galois representation at a group element.
- `w920300.w376962` — **induced_function**: Defines the induced function on G from f on subgroup H by averaging over conjugates: (1/|H|) Σ_x f(x⁻¹gx) when x⁻¹gx ∈ H. Induces a class function on G from a function on a subgroup.
- `w920300.w229611` — **decomposition_subgroup**: Defines the subgroup of Gal(L/ℚ) consisting of automorphisms that fix K pointwise (i.e., the decomposition subgroup fixing K). Identifies Gal(L/K) as a subgroup of Gal(L/ℚ) via fixed-point condition.
- `v648205.w740790` — **dedekind_zeta_rh**: For every number field K, there exists an entire function Z agreeing with (s-1)·ζ_K(s) for Re(s)>1, whose zeros in 0<Re(s)<1 lie on Re(s)=1/2. RH for Dedekind zeta functions of number fields.

## Lemma ladder

- `w257247.w765667` — DedekindConjecture.Quotient _(Depth-0 proof of the Quotient half. It obtains ⟨g, hg, h⟩ from dedekind_zeta_ratio_meromorphic_w715011 k K and uses a `first` block (exact / symm / linear_combination / simpa with mul_comm) to reconcile the orientation of the equality with the goal.)_
- `w638770.w765667` — DedekindConjecture.Compositum _(Depth-0 proof of the Compositum half. It reduces the goal through compositum_from_galois_intermediate_fields / compositum_from_galois_subfields / compositum_from_complex_intermediate_fields and feeds dedekind_zeta_lattice_identity_w353361 into the reduction, again using a `first` block for orientation.)_
- `w638770.w145054` — If A ≃+* B are number fields then dedekindZeta A s = dedekindZeta B s. _(Invariance of ζ under ring equivalence (via absNorm-preserving bijection on ideals). Used by the Compositum reductions to transport ζ across isomorphic copies of K, M, K⊔M, K⊓M.)_
- `w638770.w600904` — A Galois-case compositum statement implies DedekindConjecture.Compositum. _(Reduces arbitrary K, M to the normal closure N = normalClosure ℚ (K⊔M), which is Galois over ℚ, and uses lift/restrict identities plus dedekind_zeta_ring_equiv_invariant.)_
- `w638770.w893639` — A Subfield-version Galois statement implies DedekindConjecture.Compositum. _(Intermediate reduction: converts IntermediateField hypotheses to Subfield hypotheses via RingEquiv.subfieldCongr and dedekind_zeta_ring_equiv_invariant.)_
- `w638770.w692599` — A compositum statement for IntermediateField ℚ ℂ implies DedekindConjecture.Compositum. _(Reduces to the algebraic-closure-ℂ setting using IsAlgClosed.lift and NumberField.of_ringEquiv, transporting all four zeta values with dedekind_zeta_ring_equiv_invariant.)_
- `w920300.w696083.w715011` — dedekind_zeta_ratio_meromorphic_w552363 (internal quotient property). _(External input for Quotient; defined as main_result_13393 applied to galois_rep_L_function_property_w750324.)_
- `w920300.w696083.w353361` — dedekind_zeta_lattice_identity_w158968 (internal compositum property). _(External input for Compositum; defined as main_result_13393_alt applied to galois_rep_L_function_property_w750324.)_
- `w920300.w620515.w778041` — galois_rep_L_function_property_w165825 → dedekind_zeta_ratio_meromorphic_w552363. _(Derives the quotient identity from the core hypothesis: builds a Galois closure M of K⊆L (exists_galois_compositum), a representation ρ with character = induced-trivial difference and zero invariants (induced_char_difference_has_no_invariants, discriminant_tower_inequality), turns it into a differentiable f (artin_l_series_exponent_is_differentiable), and rewrites ζ via dedekind_zeta_as_artin_l_series.)_
- `w920300.w620515.w233032` — galois_rep_L_function_property_w165825 → dedekind_zeta_lattice_identity_w158968. _(Derives the compositum identity from the core hypothesis: builds a Galois closure M of M₀, uses mollifier_lattice_identity_no_invariants to get a representation whose character is the inclusion-exclusion combination, applies artin_l_series_exponent_is_differentiable, and rewrites the four zeta values via dedekind_zeta_intermediate_field_artin together with the Galois-correspondence identities galois_group_sup_is_inf and galois_group_inf_is_sup.)_
- `w920300.v556251.w750324` — galois_rep_L_function_property_w165825. _(Supplies the core hypothesis; built as galois_L_function_property_from_generalized_rh applied to trivial_implication_w442776 field_arithmetic_degree_condition_holds and galois_number_field_property_w741371 field_arithmetic_degree_condition_holds main_sieve_bound_holds.)_
- `w920300.w620515.w621281` — From a representation ρ of Gal(M/ℚ) with finrank of invariants = 0, produce a differentiable f : ℂ → ℂ with exp(L_function_series (rep_character_value ρ) s) = f s for Re(s) > 1. _(The bridge from representation theory to the analytic function g in the statement. Its body applies h := galois_rep_L_function_property_w165825 to ℚ, M, W, ρ, chooses data P and local_factor_frobenius_data, and uses hP P plus h0 (finrank = 0 ⇒ pow_zero, div_one) to match exp(L_function_series (rep_character_value ρ) s) with f s via uniqueness (artin_l_function_euler_product_convergence).)_
- `w920300.w620515.w579001` — For K ⊆ M Galois over ℚ, dedekindZeta K s = exp(L_function_series (induced_function (decomposition_subgroup K M) (fun _ => 1)) s) for Re(s) > 1. _(Expresses ζ_K as an exponential of an Artin/character sum in the quotient case. Body: rewrites via exp_of_galois_sum_equals_dedekind_zeta and artin_l_function_galois_invariance.)_
- `w920300.w620515.w903744` — For K : IntermediateField ℚ M₀ and M Galois over ℚ, dedekindZeta K s = exp(L_function_series (induced_function (fixing_subgroup_of_intermediate_field K M) (fun _ => 1)) s) for Re(s) > 1. _(Expresses ζ_K as an exponential of an Artin/character sum in the compositum case. Body: derives IsGalois K M and applies dedekind_zeta_as_artin_l_series plus discriminant_base_change.)_
- `w920300.w620515.w224306` — If H ≤ H' are subgroups of a finite group G, there is a ℂ-representation ρ of G with character = χ_{H} - χ_{H'} and zero-dimensional invariants. _(Produces the representation used in the quotient case (difference of induced-trivial characters).)_
- `w920300.w620515.w237447` — For subgroups H₁, H₂ of a finite group G, there is a ℂ-representation ρ with character = (χ_{H₁∩H₂} + χ_{H₁∪H₂}) - (χ_{H₁} + χ_{H₂}) and zero-dimensional invariants. _(Produces the representation used in the compositum case (inclusion-exclusion combination).)_
- `w920300.w134787.w070653` — For number fields K ⊆ L there is a field M with [Algebra K M], [Algebra L M], IsScalarTower, IsGalois ℚ M and IsGalois K M. _(Provides the common Galois closure M used by both main_result_13393 and main_result_13393_alt.)_
- `w920300.w620515.w404332` — decomposition_subgroup L M ≤ decomposition_subgroup K M. _(Subgroup inclusion needed to apply induced_char_difference_has_no_invariants in the quotient case.)_
- `w920300.w620515.w568400` — fixing_subgroup_of_intermediate_field (K₁ ⊔ K₂) M = fixing_subgroup_of_intermediate_field K₁ M ⊓ fixing_subgroup_of_intermediate_field K₂ M. _(Galois-correspondence identity turning the compositum K₁⊔K₂ into an intersection of subgroups.)_
- `w920300.w620515.w373810` — fixing_subgroup_of_intermediate_field (K₁ ⊓ K₂) M = fixing_subgroup_of_intermediate_field K₁ M ⊔ fixing_subgroup_of_intermediate_field K₂ M. _(Galois-correspondence identity turning the intersection K₁⊓K₂ into a join of subgroups.)_
- `w920300.w620515.w091917` — L_function_series (φ−ψ, s) = L_function_series (φ, s) − L_function_series (ψ, s) for Re(s) > 1. _(Linearity of the Artin L-series under subtraction; used in the quotient-case algebra.)_
- `w920300.w620515.w539098` — L_function_series (φ+ψ, s) = L_function_series (φ, s) + L_function_series (ψ, s) for Re(s) > 1. _(Linearity of the Artin L-series under addition; used in the compositum-case algebra.)_
- `w920300.v335278.w434123` — The Euler product over height-one primes converges to exp of the Artin L-function value for Re(s)>1. _(Uniqueness/convergence result used inside artin_l_series_exponent_is_differentiable to match the Euler product with f s.)_
- `w920300.v335278.w298242` — For a Galois extension L/K with Re(s) > 1, exp of the trivial-character Galois sum equals the Dedekind zeta function of K. _(Relates Galois Artin L-function to Dedekind zeta; used in dedekind_zeta_as_artin_l_series.)_
- `w920300.v335278.w677200` — For a Galois extension K/Q, the Artin L-function of an induced representation equals that of the original character. _(Shows Artin L-functions are invariant under induction from Galois extensions; used in dedekind_zeta_as_artin_l_series.)_
- `w920300.w620515.w044374` — For a number field extension M/M₀ and intermediate field K of M₀/ℚ, decomposition_subgroup K M equals fixing_subgroup_of_intermediate_field K M. _(Relates two discriminant-like invariants under base change; used in dedekind_zeta_intermediate_field_artin.)_
- `w920300.Classical.w068442` — Assuming generalized RH and a Galois-case hypothesis, every Galois representation satisfies the automorphic L-function existence property. _(Establishes automorphic L-function existence for Galois representations; combines generalized_rh_at_half and galois_number_field_property_w741371 to produce galois_rep_L_function_property_w165825.)_
- `w883580.Field.v690086.w442776` — Assuming field_arithmetic_degree_condition, the conclusion generalized_rh_at_half follows. _(A simple implication between two opaque propositions; feeds galois_L_function_property_from_generalized_rh.)_
- `w920300.v527048.w741371` — Under certain hypotheses, for any Galois number field L over ℚ with a nonempty condition, a property holds. _(Conditional result about Galois number fields satisfying a property; the Galois-case input to galois_L_function_property_from_generalized_rh.)_
- `w883580.w697485` — For every number field K, the generalized Riemann hypothesis nonvanishing property holds at σ₀ = 1/2. _(States the generalized Riemann hypothesis for all number fields at the critical line; derived from field_arithmetic_degree_condition via trivial_implication_w442776.)_
- `w920300.w314569` — The main sieve bound statement holds, asserting existence of constants giving lower and upper bounds on sieve sums. _(Top-level assertion that the sieve bound proposition is true; feeds galois_number_field_property_w741371.)_
- `w920300.w948377` — Under the same Galois-theoretic hypotheses, the conclusion galois_rep_L_function_property_w165825 holds. _(A major theorem deriving galois_rep_L_function_property_w165825 from Galois-theoretic and structural hypotheses.)_

## Proof outline

## How `DedekindConjecture.Statement` follows from the spine

The public goal is `DedekindConjecture.Statement`, which by definition is the conjunction `Quotient ∧ Compositum`. The spine supplies the two conjuncts as independent depth-0 theorems `dedekind_quotient_proved` and `compositum_proved` and then (in the unseen glue file) pairs them. The reconstruction below traces each conjunct back to its mathematical source, now using the readable names from the glossary.

### 1. The Quotient half

`dedekind_quotient_proved : DedekindConjecture.Quotient` is the depth-0 proof. Its body is a `first` block whose successful branch does:

1. `obtain ⟨g, hg, h⟩ := dedekind_zeta_ratio_meromorphic_w715011 k K`.
2. `refine ⟨g, hg, fun s hs => ?_⟩` and closes the goal from `h s hs` using one of `exact`, `exact …symm`, `linear_combination`, or `simpa [mul_comm, mul_left_comm, mul_assoc]`.

The orientation juggling is needed because `dedekind_zeta_ratio_meromorphic_w715011 : dedekind_zeta_ratio_meromorphic_w552363` states the identity as `dedekindZeta L s = f s * dedekindZeta K s`, whereas `DedekindConjecture.Quotient` wants `g s * dedekindZeta k s = dedekindZeta K s`. The `first` block absorbs this mismatch.

`dedekind_zeta_ratio_meromorphic_w715011` is itself `main_result_13393 galois_rep_L_function_property_w750324`. The implication `main_result_13393 : galois_rep_L_function_property_w165825 → dedekind_zeta_ratio_meromorphic_w552363` works as follows: given number fields `K ⊆ L`, `exists_galois_compositum` produces a Galois closure `M` of `K` and `L` over `ℚ`; `discriminant_tower_inequality` gives the subgroup inclusion `decomposition_subgroup L M ≤ decomposition_subgroup K M`; `induced_char_difference_has_no_invariants` then yields a `ℂ`-representation `ρ` of `Gal(M/ℚ)` whose character is the difference of the two induced-trivial characters and whose invariant space is zero; `artin_l_series_exponent_is_differentiable` converts `ρ` into a differentiable `f` with `exp(L_function_series (rep_character_value ρ) s) = f s`; finally `dedekind_zeta_as_artin_l_series` rewrites `ζ_K` and `ζ_L` as exponentials of the corresponding character sums, and `artin_l_series_subtraction` (linearity of `L_function_series`) plus `ring` finishes the algebra.

### 2. The Compositum half

`compositum_proved : DedekindConjecture.Compositum` is the depth-0 proof. It is also a `first` block, but it first reduces the goal through a ladder of implications and only then calls the external input `dedekind_zeta_lattice_identity_w353361 : dedekind_zeta_lattice_identity_w158968`.

The reduction ladder is:

- `compositum_from_galois_intermediate_fields` reduces arbitrary `K, M` to the Galois case by passing to the normal closure `N = normalClosure ℚ (K ⊔ M)`, using `lift_sup`/`lift_inf`/`lift_restrict` and the ring-equivalence invariance `dedekind_zeta_ring_equiv_invariant`.
- `compositum_from_galois_subfields` further reduces to a `Subfield` formulation via `RingEquiv.subfieldCongr` and `dedekind_zeta_ring_equiv_invariant`.
- `compositum_from_complex_intermediate_fields` reduces to `IntermediateField ℚ ℂ` using `IsAlgClosed.lift` and `NumberField.of_ringEquiv`, again transporting all four zeta values with `dedekind_zeta_ring_equiv_invariant`.

Each successful branch of the `first` block in `compositum_proved` instantiates one of these reductions with `dedekind_zeta_lattice_identity_w353361` (in one of several argument shapes) and reconciles orientation with the same `first`/`linear_combination`/`simpa` toolkit.

`dedekind_zeta_lattice_identity_w353361` is `main_result_13393_alt galois_rep_L_function_property_w750324`. The implication `main_result_13393_alt : galois_rep_L_function_property_w165825 → dedekind_zeta_lattice_identity_w158968` mirrors the quotient case: `exists_galois_compositum` gives a Galois closure `M` of `M₀`; `mollifier_lattice_identity_no_invariants` produces a representation `ρ` whose character is the inclusion-exclusion combination `(χ_{H₁∩H₂} + χ_{H₁∪H₂}) - (χ_{H₁} + χ_{H₂})` with zero invariants; `artin_l_series_exponent_is_differentiable` yields the differentiable `f`; `dedekind_zeta_intermediate_field_artin` rewrites the four zeta values as exponentials; the Galois-correspondence identities `galois_group_sup_is_inf` (`fixing_subgroup_of_intermediate_field (K₁⊔K₂) = fixing_subgroup_of_intermediate_field K₁ ⊓ fixing_subgroup_of_intermediate_field K₂`) and `galois_group_inf_is_sup` (`fixing_subgroup_of_intermediate_field (K₁⊓K₂) = fixing_subgroup_of_intermediate_field K₁ ⊔ fixing_subgroup_of_intermediate_field K₂`) align the subgroup arguments; and `artin_l_series_addition`/`artin_l_series_subtraction` (additivity of `L_function_series`) plus `ring` close the computation.

### 3. The common core hypothesis

Both `main_result_13393` and `main_result_13393_alt` consume the same hypothesis `galois_rep_L_function_property_w165825`, supplied by `galois_rep_L_function_property_w750324 : galois_rep_L_function_property_w165825`. Now that `galois_rep_L_function_property_w165825` and `automorphic_L_function_existence` are revealed, the core hypothesis reads:

```
∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (L ≃ₐ[K] L) V), automorphic_L_function_existence ρ
```

where `automorphic_L_function_existence ρ` says:
1. For each height-one place `v` of `𝓞 K`, there exists a local factor `P : ℂ → ℂ` satisfying `local_factor_frobenius_data ρ v P` — i.e. there exists a prime `Q` over `v`, a Galois element `σ` satisfying the Frobenius congruence, and an endomorphism `A` on the inertia-invariant subspace whose characteristic polynomial gives `P`.
2. For any such family of local factors, there exists a differentiable `f : ℂ → ℂ` such that the Euler product `∏_v (P v (|v|^{-s}))^{-1}` converges to `f s / (s-1)^{dim_ℂ V^{Gal}}` for `Re(s) > 1`.

This is the analytic engine: it asserts that Artin L-functions associated to representations of Galois groups are holomorphic (up to a pole at s=1 whose order is the dimension of the invariant space) and that their Euler products converge to meromorphic functions.

From the body of `artin_l_series_exponent_is_differentiable` we see how this is used: `h ℚ M W ρ` produces `⟨hex, hP⟩`, `choose P w403388 using hex` extracts data `P` and `local_factor_frobenius_data`, and `hP P` yields a differentiable `f` together with an identity that, after rewriting the hypothesis `h0 : Module.finrank ℂ ρ.invariants = 0` (so `pow_zero`, `div_one`), becomes `exp(L_function_series (rep_character_value ρ) s) = f s`, matched uniquely via `artin_l_function_euler_product_convergence`. Thus `galois_rep_L_function_property_w165825` is the analytic/representation-theoretic engine (an Artin-type holomorphy/non-vanishing statement) from which both zeta identities are derived.

`galois_rep_L_function_property_w750324` is built as `galois_L_function_property_from_generalized_rh (trivial_implication_w442776 field_arithmetic_degree_condition_holds) (galois_number_field_property_w741371 field_arithmetic_degree_condition_holds main_sieve_bound_holds)`. The structure `field_arithmetic_degree_condition` (`w568843`) bundles algebraic data (arithmetic object, degree bounds, base-change properties), `main_sieve_bound_statement` (`w850815`) is a complex analytic sieve estimate, and `galois_L_function_property_from_generalized_rh` (`w068442`) combines `generalized_rh_at_half` (`w697485`, derived from `field_arithmetic_degree_condition` via `trivial_implication_w442776`) and a Galois-case statement (derived from `field_arithmetic_degree_condition` and `main_sieve_bound_statement` via `galois_number_field_property_w741371`) to produce `galois_rep_L_function_property_w165825`. The bodies of `group_action_approximation_property` (`w285283`), `analytic_input_data` (`v478720`), `arith_frob_density` (`w761053`), and `main_result_w165825` (`w948377`) are still unseen and are requested.

### 4. Assembly

Putting the two depth-0 theorems together gives `DedekindConjecture.Statement = Quotient ∧ Compositum` by `And.intro dedekind_quotient_proved compositum_proved` (the glue theorem itself was not in the shown material, but the two conjuncts are fully proved above). The anchor `dedekind_zeta_rh` (`v648205.w740790`) — RH for Dedekind zeta functions — does not appear in the spine and is not used by either conjunct.

**Confidence:** medium

## Remaining gaps

- The bodies of group_action_approximation_property (w285283), analytic_input_data (v478720), arith_frob_density (w761053), and main_result_w165825 (w948377) are still unseen; how galois_L_function_property_from_generalized_rh combines trivial_implication_w442776 and galois_number_field_property_w741371 to produce galois_rep_L_function_property_w165825 is a gap.
- The final glue theorem assembling Statement = Quotient ∧ Compositum (and the role of the anchor dedekind_zeta_rh = v648205.w740790) was not among the shown declarations; dedekind_zeta_rh does not appear in the spine.
- The `first` blocks in dedekind_quotient_proved and compositum_proved contain several alternative branches; which branch succeeds is not determined from the source alone, though all branches feed the same external inputs dedekind_zeta_ratio_meromorphic_w715011 / dedekind_zeta_lattice_identity_w353361.
- Definitions L_function_series, rep_character_value, induced_function, decomposition_subgroup, fixing_subgroup_of_intermediate_field and the exact meaning of field_arithmetic_degree_condition / main_sieve_bound_statement are signature-only; their precise analytic/representation-theoretic content is inferred from usage.
- The sieve-side declarations bounded_frequency_condition_w699599, weighted_sum_over_range, sup_preservation_prop, frobenius_compatible, galois_lattice_correspondence_property, prime_interval_and_condition_prop, entropy_structure, is_dense_condition are named but their internal bodies and mutual dependencies remain unseen.