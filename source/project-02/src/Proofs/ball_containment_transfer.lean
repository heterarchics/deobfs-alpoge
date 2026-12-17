module
public import Proofs.lifting_data_conclusions
public import Proofs.polynomial_height_bounds_5

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open Fintype (card)

namespace ball_containment_aeval

private theorem poly_degree_monotone_algebraic_independence_bounding (hB : polynomial_l1_norm_height) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem degree_of_variable (hB : polynomial_l1_norm_height) {τ : Type} (i : τ) : bounded_height_number_field_structure 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem constant_one_genericity (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem zero_polynomial_satisfies_property (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : poly_index_type ι s s' r') : build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_aeval_roundtrip {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : matrix_data_bundle ι s s' r' S) :
    (mv_polynomial_generators ι s s' r').map (aeval (R := ℤ) (build_triple z)).toRingHom = z := by
  cases z
  simp [matrix_data_bundle.map, mv_polynomial_generators, build_triple]

private theorem kappa_operations_commute_with_aeval (hN : kappa_map_commutes) {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ}
    (κ : reduction_problem_data σ s s' r) {R : Type} [CommRing R] (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.indicator_polynomial z i = aeval (build_triple z) (κ.indicator_polynomial (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.lift_to_extended_index z = aeval (build_triple z) (κ.lift_to_extended_index (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.indicator_map z i = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.indicator_map (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.modified_energy_functional z D W l' = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.modified_energy_functional (mv_polynomial_generators (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (build_triple z)).toRingHom (mv_polynomial_generators (σ ⊕ Fin r) s s' r')
  rw [map_aeval_roundtrip] at h
  exact h

open scoped Classical in
def lift_variable_polynomial {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : poly_index_type ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, build_triple name k = some (nm p) then X (.inr h.choose) else 0

private theorem lift_variable_polynomial_degree_bound (hB : polynomial_l1_norm_height) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : poly_index_type ι s s' r') :
    bounded_height_number_field_structure 1 (lift_variable_polynomial (γ := γ) name nm k) := by
  unfold lift_variable_polynomial
  split_ifs
  exacts [degree_of_variable hB _, zero_polynomial_satisfies_property hB 1]

private theorem lift_variable_polynomial_eval {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ} (name : matrix_data_bundle ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_range_coverage : ∀ k φ, build_triple name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : poly_index_type ι s s' r') :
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

private theorem subst_aeval_eq {R : Type} [CommRing R] (θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ) (y : γ ⊕ Ξ → R)
    (e : subexponential_growth → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial subexponential_growth ℤ) : aeval y (aeval θ P) = aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G) {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, bounded_height_number_field_structure 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (h_cubic_bound_6 : algebraic_specialization_preservation G y w) {eval_mv_poly_map : subexponential_growth → ℚ}
    {embed_torsion : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k) (hw : ∀ k, aeval w (θ k) = embed_torsion k) {P Q : MvPolynomial subexponential_growth ℤ}
    (hP : bounded_height_number_field_structure b P) (hQ : bounded_height_number_field_structure b Q) (o : Option Ξ) (h : aeval eval_mv_poly_map Q * o.elim 1 (y ∘ .inr) = aeval eval_mv_poly_map P) :
    aeval embed_torsion Q * o.elim 1 (w ∘ .inr) = aeval embed_torsion P := by
  have hP' := (hB subexponential_growth (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB subexponential_growth (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : bounded_height_number_field_structure 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [constant_one_genericity hB 1, degree_of_variable hB _]
  have hE : bounded_height_number_field_structure G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q) (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (poly_degree_monotone_algebraic_independence_bounding hB (Nat.le_succ _) hn)
    exact poly_degree_monotone_algebraic_independence_bounding hB (by omega) hs
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : subexponential_growth → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) = aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, subst_aeval_eq θ u e he, subst_aeval_eq θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_cubic_bound_6 _ hE (by rw [homogeneous_form_eval_diophantine_approximation_main_2 y eval_mv_poly_map hy, h, sub_self])
  rwa [homogeneous_form_eval_diophantine_approximation_main_2 w embed_torsion hw, sub_eq_zero] at h0

private theorem transfer_with_auxiliary_data (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, bounded_height_number_field_structure 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (h_cubic_bound_6 : algebraic_specialization_preservation G y w) {eval_mv_poly_map : subexponential_growth → ℚ} {embed_torsion : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k)
    (hw : ∀ k, aeval w (θ k) = embed_torsion k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (frame_derivative_formula : ∀ p, w (.inr p) = v (nm p)) (full_witness_property : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial subexponential_growth ℤ × MvPolynomial subexponential_growth ℤ × ℤ × ℤ) (h₁ : bounded_height_number_field_structure b Y.1) (h₂ : bounded_height_number_field_structure b Y.2.1)
    (h : lifts_to_algebra_hom q full_witness_property μ (Prod.map (aeval eval_mv_poly_map) (Prod.map (aeval eval_mv_poly_map) id) Y)) :
    lifts_to_algebra_hom v full_witness_property μ (Prod.map (aeval embed_torsion) (Prod.map (aeval embed_torsion) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eval_mv_poly_map Y.1 = 0 := h
    have := transfer hB hG hθ h_cubic_bound_6 hy hw h₁ (zero_polynomial_satisfies_property hB b) none (by rw [map_zero, zero_mul, h'])
    show aeval embed_torsion Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_cubic_bound_6 hy hw h₁ h₂ (some p)
      (by show aeval eval_mv_poly_map Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval embed_torsion Y.2.1 * w (.inr p) = aeval embed_torsion Y.1 at this
    rwa [frame_derivative_formula, hp] at this

end ball_containment_aeval

open ball_containment_aeval in
theorem main_result_height_bound_main_4_2 : ball_containment_aeval := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h_good_regime h_cubic_bound_6 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_good_regime.branch_shift f
  obtain ⟨h_height_bound_34, hbase, h_p_divides, cl_plus_aj_bound⟩ := construction_output_height_bound_height_bound_main_4_3 hB σ s 𝓛.s r r' D W l' (𝒩.local_deriv_bound f) hs hl
  have hG : 2 * aux_bound_nwdl (card σ + r) W D l' + 2 ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' := by
    unfold combined_degree_bound_height_bound_main_4
    omega
  have hθ := lift_variable_polynomial_degree_bound (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := lift_variable_polynomial_eval 𝒩.name nm h_good_regime.named 𝓛.c q
  rw [h_good_regime.names] at hy
  have hw := lift_variable_polynomial_eval 𝒩.name nm h_good_regime.named c v
  obtain ⟨commute_data, h_50, h_kappa_commute_2, h_kappa_commute_result⟩ := kappa_operations_commute_with_aeval hN (𝒩.local_deriv_bound f) (make_rational_matrix_data 𝒩.ε x V A ν) D W l'
  obtain ⟨kappa_commute, kappa_commute_2, h_kappa_commute, h_fourth_2⟩ := kappa_operations_commute_with_aeval hN (𝒩.local_deriv_bound f) z D W l'
  have unit : ∀ P, bounded_height_number_field_structure (aux_bound_nwdl (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (build_triple (make_rational_matrix_data 𝒩.ε x V A ν)) P → IsUnit (aeval (build_triple z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_cubic_bound_6 hy hw hP (constant_one_genericity hB _) (some p) (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).1
    rw [kappa_commute_2]
    exact unit _ hbase p (hp.trans h_50)
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).2 i
    rw [kappa_commute]
    exact unit _ (h_height_bound_34 i) p (hp.trans (commute_data i))
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).1
    rw [h_kappa_commute_result] at h
    rw [h_fourth_2]
    exact transfer_with_auxiliary_data hB hG hθ h_cubic_bound_6 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_good_regime.classes f).1) _ cl_plus_aj_bound.1 cl_plus_aj_bound.2 h
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).2 i
    rw [h_kappa_commute_2] at h
    rw [h_kappa_commute]
    exact transfer_with_auxiliary_data hB hG hθ h_cubic_bound_6 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      ((h_good_regime.classes f).2 i) _ (h_p_divides i).1 (h_p_divides i).2 h

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
