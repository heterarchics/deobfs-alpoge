import Proofs.solution_lifting_property
import Proofs.polynomial_height_bounds_5

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace real_solution_property

private theorem integrality_degree_monotone_polynomial_homogenization_lift (hB : polynomial_l1_norm_height) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem mvpoly_variable_satisfies (hB : polynomial_l1_norm_height) {τ : Type} (i : τ) : main_estimates_and_descent 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem one_has_property (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem zero_has_property (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : extended_index_type_height_bound_main_4 ι s s' r') : build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_aeval_roundtrip {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : matrix_data_bundle ι s s' r' S) :
    (mv_polynomial_generators ι s s' r').map (aeval (R := ℤ) (build_triple z)).toRingHom = z := by
  cases z
  simp [matrix_data_bundle.map, mv_polynomial_generators, build_triple]

private theorem kappa_operations_commute_with_aeval (hN : kappa_map_commutes) {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ}
    (κ : reduction_problem_data σ s s' r) {R : Type} [CommRing R] (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.reduction_leading_minor z i = aeval (build_triple z) (κ.reduction_leading_minor (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.lift_to_extended_index z = aeval (build_triple z) (κ.lift_to_extended_index (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.indicator_map z i = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.indicator_map (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.power_param z D W l' = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.power_param (mv_polynomial_generators (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (build_triple z)).toRingHom (mv_polynomial_generators (σ ⊕ Fin r) s s' r')
  rw [map_aeval_roundtrip] at h
  exact h

open scoped Classical in
def lift_variable_polynomial {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : extended_index_type_height_bound_main_4 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, build_triple name k = some (nm p) then X (.inr h.choose) else 0

private theorem lift_variable_polynomial_degree_bound (hB : polynomial_l1_norm_height) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : extended_index_type_height_bound_main_4 ι s s' r') :
    main_estimates_and_descent 1 (lift_variable_polynomial (γ := γ) name nm k) := by
  unfold lift_variable_polynomial
  split_ifs
  exacts [mvpoly_variable_satisfies hB _, zero_has_property hB 1]

private theorem lift_variable_polynomial_eval {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ} (name : matrix_data_bundle ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_range_coverage : ∀ k φ, build_triple name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : extended_index_type_height_bound_main_4 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (lift_variable_polynomial name nm k) = build_triple (name.map fun o => o.elim 0 u) k := by
  rw [map_commutes_with_extract]
  unfold lift_variable_polynomial
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : build_triple name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_range_coverage k φ hk
      exact absurd ⟨p, hk⟩ h

variable {subexponential_growth γ Ξ S : Type} [CommRing S]

private theorem subst_then_aeval_equals_custom_eval {R : Type} [CommRing R] (θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ) (y : γ ⊕ Ξ → R)
    (e : subexponential_growth → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial subexponential_growth ℤ) : aeval y (aeval θ P) = aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G) {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, main_estimates_and_descent 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (h_cubic_bound_4 : algebraic_specialization_preservation G y w) {eval_mv_poly_map : subexponential_growth → F}
    {residue_char_at_height_one : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k) (hw : ∀ k, aeval w (θ k) = residue_char_at_height_one k) {P Q : MvPolynomial subexponential_growth ℤ}
    (hP : main_estimates_and_descent b P) (hQ : main_estimates_and_descent b Q) (o : Option Ξ) (h : aeval eval_mv_poly_map Q * o.elim 1 (y ∘ .inr) = aeval eval_mv_poly_map P) :
    aeval residue_char_at_height_one Q * o.elim 1 (w ∘ .inr) = aeval residue_char_at_height_one P := by
  have hP' := (hB subexponential_growth (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB subexponential_growth (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : main_estimates_and_descent 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [one_has_property hB 1, mvpoly_variable_satisfies hB _]
  have hE : main_estimates_and_descent G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q) (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (integrality_degree_monotone_polynomial_homogenization_lift hB (Nat.le_succ _) hn)
    exact integrality_degree_monotone_polynomial_homogenization_lift hB (by omega) hs
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : subexponential_growth → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) = aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, subst_then_aeval_equals_custom_eval θ u e he, subst_then_aeval_equals_custom_eval θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_cubic_bound_4 _ hE (by rw [homogeneous_form_eval_diophantine_approximation_main_2 y eval_mv_poly_map hy, h, sub_self])
  rwa [homogeneous_form_eval_diophantine_approximation_main_2 w residue_char_at_height_one hw, sub_eq_zero] at h0

private theorem transfer_with_auxiliary_data (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, main_estimates_and_descent 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (h_cubic_bound_4 : algebraic_specialization_preservation G y w) {eval_mv_poly_map : subexponential_growth → F} {residue_char_at_height_one : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k)
    (hw : ∀ k, aeval w (θ k) = residue_char_at_height_one k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (boolean_component_weight : ∀ p, w (.inr p) = v (nm p)) (full_witness_property : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial subexponential_growth ℤ × MvPolynomial subexponential_growth ℤ × ℤ × ℤ) (h₁ : main_estimates_and_descent b Y.1) (h₂ : main_estimates_and_descent b Y.2.1)
    (h : modular_correspondence q full_witness_property μ (Prod.map (aeval eval_mv_poly_map) (Prod.map (aeval eval_mv_poly_map) id) Y)) :
    modular_correspondence v full_witness_property μ (Prod.map (aeval residue_char_at_height_one) (Prod.map (aeval residue_char_at_height_one) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eval_mv_poly_map Y.1 = 0 := h
    have := transfer hB hG hθ h_cubic_bound_4 hy hw h₁ (zero_has_property hB b) none (by rw [map_zero, zero_mul, h'])
    show aeval residue_char_at_height_one Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_cubic_bound_4 hy hw h₁ h₂ (some p)
      (by show aeval eval_mv_poly_map Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval residue_char_at_height_one Y.2.1 * w (.inr p) = aeval residue_char_at_height_one Y.1 at this
    rwa [boolean_component_weight, hp] at this

end real_solution_property

open real_solution_property in
theorem main_transfer_result : real_solution_property := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h_good_regime h_cubic_bound_4 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_good_regime.branch_shift f
  obtain ⟨h_height_bound_23, hbase, h_p_divides, cl_plus_aj_bound⟩ := construction_output_height_bound_height_bound_main_4_3 hB σ s 𝓛.s r r' D W l' (𝒩.adjoin_subalgebra f) hs hl
  have hG : 2 * aux_bound_nwdl (card σ + r) W D l' + 2 ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' := by
    unfold combined_degree_bound_height_bound_main_4
    omega
  have hθ := lift_variable_polynomial_degree_bound (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := lift_variable_polynomial_eval 𝒩.name nm h_good_regime.named c₀ q
  rw [h_good_regime.names] at hy
  have hw := lift_variable_polynomial_eval 𝒩.name nm h_good_regime.named c v
  obtain ⟨commute_data, h_21, h_kappa_commute_2, h_kappa_commute_result⟩ := kappa_operations_commute_with_aeval hN (𝒩.adjoin_subalgebra f) (build_normalized_data 𝒩.ε x V A ν) D W l'
  obtain ⟨kappa_commute, kappa_commute_2, h_kappa_commute, h_fourth⟩ := kappa_operations_commute_with_aeval hN (𝒩.adjoin_subalgebra f) z D W l'
  have unit : ∀ P, main_estimates_and_descent (aux_bound_nwdl (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (build_triple (build_normalized_data 𝒩.ε x V A ν)) P → IsUnit (aeval (build_triple z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_cubic_bound_4 hy hw hP (one_has_property hB _) (some p) (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).1
    rw [kappa_commute_2]
    exact unit _ hbase p (hp.trans h_21)
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).2 i
    rw [kappa_commute]
    exact unit _ (h_height_bound_23 i) p (hp.trans (commute_data i))
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).1
    rw [h_kappa_commute_result] at h
    rw [h_fourth]
    exact transfer_with_auxiliary_data hB hG hθ h_cubic_bound_4 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_good_regime.classes f).1) _ cl_plus_aj_bound.1 cl_plus_aj_bound.2 h
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).2 i
    rw [h_kappa_commute_2] at h
    rw [h_kappa_commute]
    exact transfer_with_auxiliary_data hB hG hθ h_cubic_bound_4 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      ((h_good_regime.classes f).2 i) _ (h_p_divides i).1 (h_p_divides i).2 h

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
