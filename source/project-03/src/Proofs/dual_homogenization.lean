module
public import Proofs.countability_and_vanishing
public import Proofs.monomial_homogenization

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open MvPolynomial Filter Topology

namespace good_hypothesis

variable [Algebra dual_algebraic_closure_Q ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra dual_algebraic_closure_Q E] {x : derivation_rank_kernel_structure g M → E} {J : Type} {z : J → Fin g → ℂ}

def homogenize_mvpoly (hM : 0 < M) (D : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) :
    MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q :=
  weighted_homogenization_dual_homogenization (fun _ => ()) (fun _ : Unit => zero_cocycle hM) (fun _ => D) P

theorem dual_homogenization_evaluation {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (D : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q)
    (hD : P.totalDegree ≤ D) :
    (∀ y : derivation_rank_kernel_structure g M → K, y (zero_cocycle hM) ≠ 0 → aeval y (homogenize_mvpoly hM D P) =
      y (zero_cocycle hM) ^ D * aeval (fun c => y c / y (zero_cocycle hM)) P) ∧
    (homogenize_mvpoly hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := weighted_homogenization_properties_proved (derivation_rank_kernel_structure g M) Unit dual_algebraic_closure_Q K (fun _ => ())
    (fun _ => zero_cocycle hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (support_degree_bound_dual_homogenization _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem dual_vanishing_equivalence (hx : is_torsion_point τ hM x) (hz : generic_nonvanishing_condition_dual_homogenization M τ z)
    (h0 : ∀ j, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) (zero_cocycle hM) ≠ 0) (j : J)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) :
    aeval x P = 0 ↔ aeval (normalized_evaluation hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := dual_homogenization_evaluation (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := dual_homogenization_evaluation (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (homogenize_mvpoly hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [ideal_membership_via_vanishing, hx1] at hrel
  have h_val_cj_eq_cprime := hC (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [h_val_cj_eq_cprime] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (homogenize_mvpoly hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, eval_point_pair] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, eval_point_pair]
      rw [h_val_cj_eq_cprime]
      exact mul_eq_zero_of_right _ h

theorem dual_algebra_homomorphism_existence (hx : is_torsion_point τ hM x) (hz : generic_nonvanishing_condition_dual_homogenization M τ z)
    (h0 : ∀ j, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) (zero_cocycle hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[dual_algebraic_closure_Q] ℂ, ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, ev (aeval x P) = aeval (normalized_evaluation hM τ (z j)) P :=
  extend_algebra_homomorphism_dual_homogenization x hx.1 _ (dual_vanishing_equivalence hx hz h0 j)

theorem eval_agrees_on_aeval_image (hx : is_torsion_point τ hM x) {w : Fin g → ℂ}
    (hw : theta_series_with_shift_gaussian_theta_transformations_3 M τ w (zero_cocycle hM) ≠ 0) {ev : E →ₐ[dual_algebraic_closure_Q] ℂ}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, ev (aeval x P) = aeval (normalized_evaluation hM τ w) P) : theta_evaluation_condition τ x w ev := by
  unfold theta_evaluation_condition proportional_to_embedding
  refine ⟨theta_series_with_shift_gaussian_theta_transformations_3 M τ w (zero_cocycle hM), funext fun c => ?_⟩
  have := homogeneous_form_eval_diophantine_approximation_main_2 (X c)
  rw [aeval_X, aeval_X] at this
  show _ = theta_series_with_shift_gaussian_theta_transformations_3 M τ w (zero_cocycle hM) * ev (x c)
  rw [this, normalized_evaluation]
  field_simp

theorem linear_independence_coefficient_vanishing_dual_homogenization (hx : is_torsion_point τ hM x) (hτ : is_admissible_theta τ)
    (kernel_nonzero : ∀ w, theta_series_with_shift_gaussian_theta_transformations_3 M τ w ≠ 0) (h_second_component_11 : DenseRange (affine_transform τ))
    (hd : ∀ c : derivation_rank_kernel_structure g M, Differentiable ℂ fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c)
    [Fintype J] [DecidableEq J] (hz : generic_nonvanishing_condition_dual_homogenization M τ z)
    (h0 : ∀ j, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) (zero_cocycle hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} dual_algebraic_closure_Q)
    (P : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) (hP : LinearIndependent dual_algebraic_closure_Q fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => normalized_evaluation hM τ (z p.1.1) p.1.2) (A i) *
      aeval (normalized_evaluation hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => normalized_evaluation hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := zero_cocycle (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let proj_to_j_ne : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let h_a_b_prop : {b : J // b ≠ j} → {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let is_real_differentiable : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q := fun k => homogenize_mvpoly hM D (P k)
  let poly_map_def : Fin n → MvPolynomial {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} dual_algebraic_closure_Q :=
    fun k => weighted_homogenization_dual_homogenization proj_to_j_ne h_a_b_prop (fun _ => D') (A k)
  have h_divisor : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, fiber_degree_count proj_to_j_ne b m ≤ D' := fun k m hm b =>
    (support_degree_bound_dual_homogenization proj_to_j_ne b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => weighted_homogenization_properties_proved _ _ dual_algebraic_closure_Q ℂ proj_to_j_ne h_a_b_prop (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have h_det_eq : ∀ k, aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z p.1.1) p.1.2) (poly_map_def k) =
      (∏ b : {b : J // b ≠ j}, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => normalized_evaluation hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have h_matrix_identity : ∀ k (w : Fin g → ℂ), theta_series_with_shift_gaussian_theta_transformations_3 M τ w c0 ≠ 0 →
      aeval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) (is_real_differentiable k) = theta_series_with_shift_gaussian_theta_transformations_3 M τ w c0 ^ D * aeval (normalized_evaluation hM τ w) (P k) :=
    fun k w hw => (dual_homogenization_evaluation (K := ℂ) D (P k) (h_divisor k)).1 _ hw
  have hPx : ∀ k, aeval x (is_real_differentiable k) = aeval x (P k) := fun k => by
    rw [(dual_homogenization_evaluation (K := E) D (P k) (h_divisor k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hp_bound : ∀ k, (is_real_differentiable k).IsHomogeneous D := fun k => (dual_homogenization_evaluation (K := ℂ) D (P k) (h_divisor k)).2
  let G : MvPolynomial (J × derivation_rank_kernel_structure g M) dual_algebraic_closure_Q :=
    ∑ k, rename Subtype.val (poly_map_def k) * rename (fun c => (j, c)) (is_real_differentiable k)
  have h_poly_weight_bounded : ∀ w : J → Fin g → ℂ, aeval (eval_point_pair M τ w) G = ∑ k,
      aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (w p.1.1) p.1.2) (poly_map_def k) *
        aeval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (w j) c) (is_real_differentiable k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (eval_point_pair M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [h_poly_weight_bounded]
    have : ∀ k, aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z p.1.1) p.1.2) (poly_map_def k) *
        aeval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) c) (is_real_differentiable k) =
        ((∏ b : {b : J // b ≠ j}, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z b.1) c0 ^ D') * theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => normalized_evaluation hM τ (z p.1.1) p.1.2) (A k) *
            aeval (normalized_evaluation hM τ (z j)) (P k)) := fun k => by
      rw [h_det_eq k, h_matrix_identity k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have h_g_d_c : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ (q (proj_to_j_ne p))) p.1.2) (poly_map_def k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [proportional_to_embedding] at hq
    choose y κ h_choice_2 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => kernel_nonzero (affine_transform τ (q b)) (by rw [h_choice_2 b, hb, zero_smul])
    let α : Fin n → dual_algebraic_closure_Q := fun k => aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => y (proj_to_j_ne p) p.1.2) (poly_map_def k)
    have homogeneous_scaling_identity : ∀ k, aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} =>
        theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ (q (proj_to_j_ne p))) p.1.2) (poly_map_def k) = (∏ b, κ b ^ D') * algebraMap dual_algebraic_closure_Q ℂ (α k) := fun k => by
      have e : (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ (q (proj_to_j_ne p))) p.1.2) =
          fun p => κ (proj_to_j_ne p) * (algebraMap dual_algebraic_closure_Q ℂ ∘ fun p => y (proj_to_j_ne p) p.1.2) p := by
        funext p
        rw [h_choice_2]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap dual_algebraic_closure_Q ℂ ∘ fun p => y (proj_to_j_ne p) p.1.2), aeval_algebraMap_apply]
    have sum_abs_nonneg : ∀ kronecker_delta_index : Fin g → ℂ,
        ∑ k, algebraMap dual_algebraic_closure_Q ℂ (α k) * aeval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ kronecker_delta_index c) (is_real_differentiable k) = 0 := by
      intro kronecker_delta_index
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then kronecker_delta_index else affine_transform τ (q ⟨b', h⟩)
      have := hG w
      rw [h_poly_weight_bounded] at this
      have embed_torsion : (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (w p.1.1) p.1.2) =
          fun p => theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ (q (proj_to_j_ne p))) p.1.2 := funext fun p => by
        show theta_series_with_shift_gaussian_theta_transformations_3 M τ (w p.1.1) p.1.2 = theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = affine_transform τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = kronecker_delta_index := by simp [w]
      simp only [embed_torsion, homogeneous_scaling_identity, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q := ∑ k, α k • is_real_differentiable k
    have not_in_vanishing_ideal_2 : Q ∈ extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M := (ideal_membership_via_vanishing Q).2 fun kronecker_delta_index => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact sum_abs_nonneg kronecker_delta_index
    have q_is_homogeneous : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (hp_bound k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D q_is_homogeneous).2 not_in_vanishing_ideal_2
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [homogeneous_scaling_identity k, hα k, map_zero, mul_zero]
  have cubic_diophantine_bound_for_helper_fn : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (v (proj_to_j_ne p)) p.1.2) (poly_map_def k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M τ (v (proj_to_j_ne p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (proj_to_j_ne p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (v (proj_to_j_ne p)) p.1.2) (poly_map_def k) :=
      (differentiability_of_multivariate_polynomial_composition (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => theta_series_with_shift_gaussian_theta_transformations_3 M τ (v (proj_to_j_ne p)) p.1.2) hp (poly_map_def k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => affine_transform τ (q b) :=
      DenseRange.piMap fun _ => h_second_component_11
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => h_g_d_c q k)) v
  have := (cubic_diophantine_bound_for_helper_fn i fun b => z b.1 :
    aeval (fun p : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z p.1.1) p.1.2) (poly_map_def i) = 0)
  rw [h_det_eq i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem conjugate_pairwise_independent (hx : is_torsion_point τ hM x) (hτ : is_admissible_theta τ)
    (kernel_nonzero : ∀ w, theta_series_with_shift_gaussian_theta_transformations_3 M τ w ≠ 0) (h_second_component_11 : DenseRange (affine_transform τ))
    (hd : ∀ c : derivation_rank_kernel_structure g M, Differentiable ℂ fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c)
    [Fintype J] [DecidableEq J] (hz : generic_nonvanishing_condition_dual_homogenization M τ z)
    (h0 : ∀ j, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) (zero_cocycle hM) ≠ 0) (ev : J → E →ₐ[dual_algebraic_closure_Q] ℂ)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q), ev j (aeval x P) = aeval (normalized_evaluation hM τ (z j)) P) :
    modular_pairing_condition (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] ℂ :=
    aeval fun p => normalized_evaluation hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin dual_algebraic_closure_Q (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := element_is_fraction x hx.1 y
    rw [map_div₀, homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := adjoin_element_is_ratio_of_algebra_map Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have h_exists_poly : ∀ k, ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := element_is_fraction x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ h_log_height_nonneg_2 using h_exists_poly
  set d : E := ∏ l, aeval x (Q l) with d_finrank
  set d_a_param : ℂ := ∏ l, Φ (B l) with prod_phi_b
  have moller_character_formula : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h_log_height_nonneg_2 l
  have prod_ne_zero_2 : d_a_param ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × derivation_rank_kernel_structure g M // p.1 ≠ j} dual_algebraic_closure_Q :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, d_finrank]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [h_log_height_nonneg_2 k]
  have hA' : ∀ k, Φ (A' k) = cf k * d_a_param := fun k => by
    simp only [A', map_mul, map_prod, hAB k, prod_phi_b]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have h_linear_map_3 : LinearIndependent dual_algebraic_closure_Q fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right moller_character_formula
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (normalized_evaluation hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (normalized_evaluation hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← homogeneous_form_eval_diophantine_approximation_main_2, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * d_a_param * (ev j (a k) * ev j d)
        = (d_a_param * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := linear_independence_coefficient_vanishing_dual_homogenization hx hτ kernel_nonzero h_second_component_11 hd hz h0 j A' P' h_linear_map_3 hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right prod_ne_zero_2)

end good_hypothesis

open good_hypothesis in
public theorem dual_theta_ramsey_implication : prop_order_nonvanishing := by
  intro h_intro_var_15 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨kernel_nonzero, -, -, h_second_component_11, -, hdc⟩ := h_intro_var_15 g M hM τ hEven hτ
  refine ⟨field_countable_over_countable_base x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [generic_nonvanishing_residual (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) (zero_cocycle hM) ≠ 0 := fun j => hz.generic_implies_nonvanishing_at_each (hdc _).2 j
  choose ev homogeneous_form_eval_diophantine_approximation_main_2 using fun j => dual_algebra_homomorphism_existence hx hz h0 j
  exact ⟨ev, fun j => eval_agrees_on_aeval_image hx (h0 j) (homogeneous_form_eval_diophantine_approximation_main_2 j),
    conjugate_pairwise_independent hx hτ kernel_nonzero h_second_component_11 (fun c => (hdc c).1) hz h0 ev homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
