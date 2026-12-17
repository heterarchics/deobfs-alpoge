module
public import Proofs.empty_module_41

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler

namespace det_and_poly_imp_submodule

open Polynomial in
def aeval_shifted_eval {L J : Type} [Field L] [DecidableEq J] (j₀ : J) : MvPolynomial J L →ₐ[L] (MvPolynomial J L)[X] :=
  MvPolynomial.aeval fun j => C (MvPolynomial.X j) + if j = j₀ then X else 0

section approximation_condition_weighted_triple_approximation
variable {L M J : Type} [Field L] [CharZero L] (S' : normed_valuation_structure (MvPolynomial J L) M) (w : M → ℤ)

def coeff_in_valuation_set (f : Polynomial (MvPolynomial J L)) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ

theorem coeff_in_valuation_set_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial (MvPolynomial J L)) {α : M → ℤ} {ρ : ℝ}
    (hf : ∀ k ∈ s, coeff_in_valuation_set S' w (f k) α ρ) : coeff_in_valuation_set S' w (∑ k ∈ s, f k) α ρ := fun i => by
  rw [Polynomial.finsetSum_coeff]
  exact Submodule.sum_mem _ fun k hk => hf k hk i

theorem coeff_in_valuation_set_mul {f g : Polynomial (MvPolynomial J L)} {α β : M → ℤ} {ρ σ : ℝ}
    (hf : coeff_in_valuation_set S' w f α ρ) (hg : coeff_in_valuation_set S' w g β σ) : coeff_in_valuation_set S' w (f * g) (α + β) (ρ + σ) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : α + x.1 • w + (β + x.2 • w) = α + β + i • w := by
    rw [← hx', add_smul]
    abel
  have := S'.mul_mem _ _ _ _ _ _ (hf x.1) (hg x.2)
  rwa [key] at this

end approximation_condition_weighted_triple_approximation

section Shift
variable {L M J : Type} [Field L] [CharZero L] [DecidableEq J] (S : normed_valuation_structure L M) (wt : J → M → ℤ)
  (S' : normed_valuation_structure (MvPolynomial J L) M) (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j₀ : J)
include hS'

theorem const_coeff_in_valuation_set {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) : MvPolynomial.C a ∈ S'.V α ρ := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using ha
  · exact zero_mem _

theorem variable_j_in_valuation (j : J) : MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.sum_single_index (by simp)]
    simpa using S.one_mem
  · exact zero_mem _

theorem shifted_const_valuation {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) :
    coeff_in_valuation_set S' (wt j₀) (aeval_shifted_eval j₀ (MvPolynomial.C a)) α ρ := by
  intro i
  rw [aeval_shifted_eval, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using const_coeff_in_valuation_set S wt S' hS' ha
  · exact zero_mem _

theorem shifted_variable_valuation (j : J) : coeff_in_valuation_set S' (wt j₀) (aeval_shifted_eval j₀ (MvPolynomial.X j)) (-wt j) 0 := by
  intro i
  rw [aeval_shifted_eval, MvPolynomial.aeval_X, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hj : j = j₀
  · subst hj
    simp only [ite_true, Polynomial.coeff_X]
    rcases i with _ | _ | i
    · simpa using variable_j_in_valuation S wt S' hS' j
    · simpa using S'.one_mem
    · simp
  · simp only [hj, ite_false, Polynomial.coeff_zero, add_zero]
    split_ifs with h
    · subst h
      simpa using variable_j_in_valuation S wt S' hS' j
    · exact zero_mem _

theorem shifted_variable_power_valuation (j : J) (k : ℕ) :
    coeff_in_valuation_set S' (wt j₀) (aeval_shifted_eval j₀ (MvPolynomial.X j ^ k)) (-(k • wt j)) 0 := by
  induction k with
  | zero =>
    intro i
    rw [pow_zero, map_one, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using S'.one_mem
    · exact zero_mem _
  | succ k ih =>
    have := coeff_in_valuation_set_mul S' (wt j₀) ih (shifted_variable_valuation S wt S' hS' j₀ j)
    rw [pow_succ, map_mul]
    convert this using 1
    · rw [succ_nsmul]
      abel
    · simp

theorem shifted_monomial_valuation (β : J →₀ ℕ) {a : L} {α : M → ℤ} {ρ : ℝ}
    (ha : a ∈ S.V (α + β.sum fun j k => k • wt j) ρ) :
    coeff_in_valuation_set S' (wt j₀) (aeval_shifted_eval j₀ (MvPolynomial.monomial β a)) α ρ := by
  have H_product_rule : ∀ s : Finset J, coeff_in_valuation_set S' (wt j₀)
      (aeval_shifted_eval j₀ (∏ j ∈ s, MvPolynomial.X j ^ β j)) (-(∑ j ∈ s, β j • wt j)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, map_one, Polynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S'.one_mem
      · exact zero_mem _
    | insert j s hj ih =>
      have := coeff_in_valuation_set_mul S' (wt j₀) (shifted_variable_power_valuation S wt S' hS' j₀ j (β j)) ih
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj]
      convert this using 1
      · abel
      · simp
  have := coeff_in_valuation_set_mul S' (wt j₀) (shifted_const_valuation S wt S' hS' j₀ ha) (H_product_rule β.support)
  have e1 : (α + β.sum fun j k => k • wt j) + -∑ j ∈ β.support, β j • wt j = α := by
    rw [Finsupp.sum]
    abel
  rw [e1, add_zero] at this
  rw [MvPolynomial.monomial_eq, map_mul]
  exact this

theorem shifted_polynomial_valuation {H : MvPolynomial J L} {α : M → ℤ} {ρ : ℝ} (hH : S.Poly wt H α ρ) :
    coeff_in_valuation_set S' (wt j₀) (aeval_shifted_eval j₀ H) α ρ := by
  rw [← MvPolynomial.support_sum_monomial_coeff H, map_sum]
  exact coeff_in_valuation_set_sum S' _ _ _ fun β _ => shifted_monomial_valuation S wt S' hS' j₀ β (hH β)

end Shift


section Resultant
variable {L M J : Type} [Field L] [CharZero L] (S' : normed_valuation_structure (MvPolynomial J L) M) (w : M → ℤ)

theorem sum_range_split_identity (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), i = n ^ 2 + 2 * ∑ i ∈ Finset.range n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem fin_sum_split_identity (n : ℕ) :
    ∑ i : Fin (n + n), ((i : ℕ) : ℤ) = (n : ℤ) ^ 2 + 2 * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
  have h := sum_range_split_identity n
  rw [two_mul n, ← Fin.sum_univ_eq_sum_range (fun i => i) (n + n),
    ← Fin.sum_univ_eq_sum_range (fun i => i) n] at h
  exact_mod_cast h

theorem resultant_in_valuation_set (hD : determinant_filtration_bound) {f g : Polynomial (MvPolynomial J L)} (n : ℕ) {α : M → ℤ} {ρ : ℝ}
    (hf : coeff_in_valuation_set S' w f α ρ) (hg : coeff_in_valuation_set S' w g α ρ) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ) := by
  have h := hD (MvPolynomial J L) M S' (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ)) (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) ?_
  · rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, fin_sum_split_identity, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact zero_mem _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact zero_mem _

end Resultant

section structure_equivalence_section_bundle_quotient
variable {L J : Type} [Field L] [Fintype J] [DecidableEq J] {g : ℕ}

def mv_polynomial_eval_ring_hom_shifted_valuation_coefficients (u : J → Fin g → L) : MvPolynomial (Fin g) L →+* MvPolynomial J L :=
  (MvPolynomial.aeval fun a => ∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j :
    MvPolynomial (Fin g) L →ₐ[L] MvPolynomial J L).toRingHom

theorem map_aeval_substitution (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v)
    (H : MvPolynomial (Fin g) L) :
    (bounded_height_framework.valuation_transcendence_main.shifted_aeval_polynomial v H).map (mv_polynomial_eval_ring_hom_shifted_valuation_coefficients u) = aeval_shifted_eval j₀ (edge_point u H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [bounded_height_framework.valuation_transcendence_main.shifted_aeval_polynomial, edge_point, aeval_shifted_eval, mv_polynomial_eval_ring_hom_shifted_valuation_coefficients]
  | add p q hp hq =>
    rw [bounded_height_framework.valuation_transcendence_main.shifted_aeval_polynomial, edge_point] at hp hq ⊢
    rw [map_add, Polynomial.map_add, hp, hq, map_add, map_add]
  | mul_X p a hp =>
    rw [bounded_height_framework.valuation_transcendence_main.shifted_aeval_polynomial, edge_point] at hp ⊢
    rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
    congr 1
    simp [aeval_shifted_eval, mv_polynomial_eval_ring_hom_shifted_valuation_coefficients, mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', hu,
      Polynomial.C_mul]

theorem resultant_commutes_with_specialization (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v) (n : ℕ)
    (H₁ H₂ : MvPolynomial (Fin g) L) :
    edge_point u (bounded_height_framework.valuation_transcendence_main.shifted_resultant n v H₁ H₂) =
      Polynomial.resultant (aeval_shifted_eval j₀ (edge_point u H₁)) (aeval_shifted_eval j₀ (edge_point u H₂)) n n := by
  rw [← map_aeval_substitution u v j₀ hu, ← map_aeval_substitution u v j₀ hu, Polynomial.resultant_map_map]
  rfl

end structure_equivalence_section_bundle_quotient


section unit_quotient_valuation_residue
variable {L Ω σ : Type} [Field L] [CharZero L] [Field Ω] [Algebra L Ω]

omit [CharZero L] in
theorem eval_of_aeval_linear_substitution (H : MvPolynomial σ L) (z : σ → Ω) (w : σ → L) (t : Ω) :
    (MvPolynomial.aeval (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X)
        H).eval t = MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem aeval_invariant_under_translation (H : MvPolynomial σ L) (w : σ → L)
    (hw : ∀ s : L, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (s * w a)) H = H)
    (z : σ → Ω) (t : Ω) :
    MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H = MvPolynomial.aeval z H := by
  set p := MvPolynomial.aeval
    (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X) H with hp
  have bounded_integral_power_and_root : ∀ s : L, (p - Polynomial.C (MvPolynomial.aeval z H)).IsRoot (algebraMap L Ω s) := by
    intro s
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hp, eval_of_aeval_linear_substitution, sub_eq_zero]
    conv_rhs => rw [← hw s]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
    congr 1
    funext a
    simp
  have h0 : p - Polynomial.C (MvPolynomial.aeval z H) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap L Ω).injective)
    rintro _ ⟨s, rfl⟩
    exact bounded_integral_power_and_root s
  have := congrArg (Polynomial.eval t) h0
  rwa [Polynomial.eval_sub, Polynomial.eval_C, hp, eval_of_aeval_linear_substitution, Polynomial.eval_zero, sub_eq_zero] at this

theorem homogeneous_invariant_vanishes_on_span {n : ℕ} (hn : 0 < n) (W : Submodule L (σ → L)) (H : MvPolynomial σ L)
    (hH : H.IsHomogeneous n)
    (hinv : ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H)
    {y : σ → Ω} (hy : y ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) :
    MvPolynomial.aeval y H = 0 := by
  have key : ∀ x ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))),
      ∀ (t : Ω) (z : σ → Ω), MvPolynomial.aeval (z + t • x) H = MvPolynomial.aeval z H := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro t z
      have e : z + t • (fun a => algebraMap L Ω (w a)) = fun a => z a + t * algebraMap L Ω (w a) := by
        funext a
        simp
      rw [e]
      exact aeval_invariant_under_translation H w (fun s => by simpa using hinv (s • w) (W.smul_mem s hw)) z t
    | zero => intro t z; simp
    | add x x' _ _ hx hx' => intro t z; rw [smul_add, ← add_assoc, hx', hx]
    | smul c x _ hx => intro t z; rw [smul_smul, hx]
  have h := key y hy 1 0
  rw [one_smul, zero_add] at h
  rw [h, MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq, hH.coeff_eq_zero (by simpa using hn.ne),
    map_zero]

omit [CharZero L] in
theorem span_membership_implies_submodule_membership [Fintype σ] [DecidableEq σ] (W : Submodule L (σ → L)) (v : σ → L)
    (boolean_component_weight : (fun a => algebraMap L Ω (v a)) ∈
      Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) : v ∈ W := by
  by_contra hnot
  obtain ⟨f, hfv, h_orthogonal_3⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let ψ : (σ → Ω) →ₗ[Ω] Ω :=
    ∑ a, algebraMap L Ω (f fun b => if a = b then 1 else 0) • LinearMap.proj a
  have hψ : ∀ x : σ → L, ψ (fun a => algebraMap L Ω (x a)) = algebraMap L Ω (f x) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [ψ, Algebra.smul_def, mul_comm]
  have hle : Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))) ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
    have hw' : f w ∈ W.map f := Submodule.mem_map_of_mem hw
    rw [h_orthogonal_3, Submodule.mem_bot] at hw'
    rw [hw', map_zero]
  have h := hle boolean_component_weight
  rw [LinearMap.mem_ker, hψ] at h
  exact hfv ((map_eq_zero_iff _ (algebraMap L Ω).injective).mp h)

end unit_quotient_valuation_residue

section Invariance
variable {L : Type} [Field L] {g : ℕ}

theorem zero_set_closed_under_addition {G : MvPolynomial (Fin g) L} {a b : Fin g → L}
    (ha : bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift G a) (hb : bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift G b) :
    bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift G (a + b) := by
  unfold bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift at *
  calc MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((a + b) i)) G
      = MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (b i)) G) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 1
        congr 1
        funext i
        simp [add_assoc]
    _ = G := by rw [hb, ha]

end Invariance


theorem scalar_multiple_in_valuation_set {L M J : Type} [Field L] [CharZero L] (S' : normed_valuation_structure (MvPolynomial J L) M)
    {α : M → ℤ} {ρ : ℝ} (m e : ℕ) {x : MvPolynomial J L} (hx : x ∈ S'.V α ρ) : ((m : L) ^ e) • x ∈ S'.V α ρ := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul L]
  exact nsmul_mem hx _

theorem submodule_extension_preserves_poly_conditions (hD : determinant_filtration_bound) (hP : poly_valuation_lift) (hh : bounded_height_framework.valuation_transcendence_main.resultant_homogeneous_degree_valuation_transcendence_main)
    (hi : bounded_height_framework.valuation_transcendence_main.taylor_dehomogenize_resultant) (hz : bounded_height_framework.valuation_transcendence_main.resultant_zero_set_extension) (L : Type) [Field L] [CharZero L]
    (g : ℕ) (W : Submodule L (Fin g → L)) (n : ℕ) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L)
    (hs : invariant_ideal_zeros_condition W n ℋ) (boolean_component_weight : v ∉ W) :
    ∃ h_set, invariant_ideal_zeros_condition (W ⊔ Submodule.span L {v}) (n ^ 2) h_set ∧
      ∀ (M J : Type) [Fintype J] (S : normed_valuation_structure L M) (wt : J → M → ℤ) (u : J → Fin g → L) (j : J)
        (α : M → ℤ) (ρ : ℝ), u j = v → (∀ H ∈ ℋ, S.Poly wt (edge_point u H) α ρ) →
          ∀ H ∈ h_set, S.Poly wt (edge_point u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{1}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [Finset.mem_singleton.mp hH]
      exact MvPolynomial.isHomogeneous_one _ _
    · intro H hH w _
      rw [Finset.mem_singleton.mp hH, map_one]
    · intro y hy
      have := hy 1 (Finset.mem_singleton_self _)
      simp at this
    · intro M J _ S wt u j α ρ _ _ H hH β
      rw [Finset.mem_singleton.mp hH, edge_point, map_one, MvPolynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S.one_mem
      · exact zero_mem _
  let partial_sum_of_derivative_norms : Fin ℋ.card → MvPolynomial (Fin g) L := fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_def_x : ∀ i, partial_sum_of_derivative_norms i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, partial_sum_of_derivative_norms i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [partial_sum_of_derivative_norms]⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (partial_sum_of_derivative_norms i) = 0) ↔ y ∈ bounded_height_framework.valuation_transcendence_main.scalar_extension_submodule_valuation_transcendence_main (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact homogeneous_invariant_vanishes_on_span hn W (partial_sum_of_derivative_norms i) (hs.homogeneous _ (h_def_x i)) (hs.invariant _ (h_def_x i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (partial_sum_of_derivative_norms i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine boolean_component_weight (span_membership_implies_submodule_membership (Ω := AlgebraicClosure L) W v ((house_zero_eq_zero_house_function_and_theta_polynomials _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P
        = algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • partial_sum_of_derivative_norms j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_def_x j)).C_mul _
  have group_convolution_form : ∀ κ, bounded_height_framework.valuation_transcendence_main.linear_combination_resultants n v (partial_sum_of_derivative_norms i₁) partial_sum_of_derivative_norms κ = bounded_height_framework.valuation_transcendence_main.shifted_resultant n v (partial_sum_of_derivative_norms i₁) (H₂ κ) :=
    fun κ => rfl
  refine ⟨Finset.univ.image (bounded_height_framework.valuation_transcendence_main.linear_combination_resultants n v (partial_sum_of_derivative_norms i₁) partial_sum_of_derivative_norms), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [group_convolution_form, sq]
    exact hh L g n v _ _ (hs.homogeneous _ (h_def_x i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := hi L g n v _ _ (hs.homogeneous _ (h_def_x i₁)) (hH₂ κ)
    have ti₂ : bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift (H₂ κ) w₀ := by
      unfold bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_def_x j) w₀ hw₀]
    rw [group_convolution_form]
    exact zero_set_closed_under_addition (hinv.2 w₀ (hs.invariant _ (h_def_x i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (hz L (AlgebraicClosure L) g n ℋ.card partial_sum_of_derivative_norms W v i₁ (fun j => hs.homogeneous _ (h_def_x j)) house_zero_eq_zero_house_function_and_theta_polynomials hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · intro M J _ S wt u j α ρ hu log_height_upper_bound_height_bounds_and_monotonicity G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨S', hS'⟩ := hP L M S J wt
    have h₁ := shifted_polynomial_valuation S wt S' hS' j (log_height_upper_bound_height_bounds_and_monotonicity _ (h_def_x i₁))
    have h₂ : coeff_in_valuation_set S' (wt j) (aeval_shifted_eval j (edge_point u (H₂ κ))) α ρ := by
      refine shifted_polynomial_valuation S wt S' hS' j ((hS' _ _ _).mp ?_)
      simp only [H₂, edge_point, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ => scalar_multiple_in_valuation_set S' _ _ ((hS' _ _ _).mpr (log_height_upper_bound_height_bounds_and_monotonicity _ (h_def_x i)))
    have hres := resultant_in_valuation_set S' (wt j) hD n h₁ h₂
    rw [← resultant_commutes_with_specialization u v j hu, ← group_convolution_form] at hres
    exact (hS' _ _ _).mp hres

section Transport
variable {L : Type} [Field L] {A B : Type}

theorem eval_commutes_with_rename_shifted_valuation_coefficients {J : Type} [Fintype J] (u : J → B → L) (f : A → B) (H : MvPolynomial A L) :
    edge_point u (MvPolynomial.rename f H) = edge_point (fun j => u j ∘ f) H := by
  rw [edge_point, edge_point, MvPolynomial.aeval_rename]
  rfl

theorem submodule_condition_preserved_under_equiv [DecidableEq (MvPolynomial B L)] {W : Submodule L (A → L)} {n : ℕ}
    {ℋ : Finset (MvPolynomial A L)} (e : A ≃ B) (hs : invariant_ideal_zeros_condition W n ℋ) :
    invariant_ideal_zeros_condition (W.map (LinearMap.funLeft L L e.symm)) n (ℋ.image (MvPolynomial.rename e)) where
  homogeneous := by
    intro G hG
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    exact (hs.homogeneous H hH).rename_isHomogeneous
  invariant := by
    intro G hG w' hw'
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
    have h := congrArg (MvPolynomial.rename e) (hs.invariant H hH w hw)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
    rw [MvPolynomial.aeval_rename]
    convert h using 3
    funext a
    simp
  zeros := by
    intro y hy
    have hy' : y ∘ e ∈ Submodule.span (AlgebraicClosure L)
        ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L))) := by
      apply hs.zeros
      intro H hH
      rw [← MvPolynomial.aeval_rename]
      exact hy _ (Finset.mem_image_of_mem _ hH)
    have is_unit_preserved_under_ring_map := Submodule.mem_map_of_mem
      (f := LinearMap.funLeft (AlgebraicClosure L) (AlgebraicClosure L) e.symm) hy'
    rw [Submodule.map_span] at is_unit_preserved_under_ring_map
    convert Submodule.span_mono ?_ is_unit_preserved_under_ring_map using 1
    · funext b
      simp
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨LinearMap.funLeft L L e.symm w, Submodule.mem_map_of_mem hw, by funext b; simp⟩

end Transport

end det_and_poly_imp_submodule

theorem main_result_heights_valuations_kahler_4 (hh : bounded_height_framework.valuation_transcendence_main.resultant_homogeneous_degree_valuation_transcendence_main) (hi : bounded_height_framework.valuation_transcendence_main.taylor_dehomogenize_resultant)
    (hz : bounded_height_framework.valuation_transcendence_main.resultant_zero_set_extension) : det_and_poly_imp_submodule := by
  intro hD hP L A _ _ _ W n ℋ v hs boolean_component_weight
  classical
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_phi_eq_sum : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_w_eq_v : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact boolean_component_weight (h_w_eq_v ▸ hw)
  obtain ⟨h_submodule_extension, hsF, h_submodule_cond⟩ := det_and_poly_imp_submodule.submodule_extension_preserves_poly_conditions hD hP hh hi hz L _ (W.map φ) n
    (ℋ.image (MvPolynomial.rename e)) (φ v) (det_and_poly_imp_submodule.submodule_condition_preserved_under_equiv e hs) h_phi_eq_sum
  refine ⟨h_submodule_extension.image (MvPolynomial.rename e.symm), ?_, ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact det_and_poly_imp_submodule.submodule_condition_preserved_under_equiv e.symm hsF
  · intro M J _ S wt u j α ρ hu log_height_upper_bound_height_bounds_and_monotonicity G hG
    obtain ⟨valuation_height_framework, h_option_equiv_eq, rfl⟩ := Finset.mem_image.mp hG
    rw [det_and_poly_imp_submodule.eval_commutes_with_rename_shifted_valuation_coefficients]
    refine h_submodule_cond M J S wt (fun j => u j ∘ e.symm) j α ρ (by rw [hu]; rfl) ?_ valuation_height_framework h_option_equiv_eq
    intro H hH
    obtain ⟨H₀, h_mem_ideal, rfl⟩ := Finset.mem_image.mp hH
    rw [det_and_poly_imp_submodule.eval_commutes_with_rename_shifted_valuation_coefficients]
    convert log_height_upper_bound_height_bounds_and_monotonicity H₀ h_mem_ideal using 3
    funext a
    simp

end valuation_height_bounds_4.heights_valuations_kahler
