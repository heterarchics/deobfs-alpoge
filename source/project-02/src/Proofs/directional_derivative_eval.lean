import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace directional_derivative_presentation

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def gen_element_of_index_schanuel_main_existence : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma eval_at_apply (p : MvPolynomial (Fin (n + 1)) A) :
    gen_element_of_index_schanuel_main_existence P p = algebraMap B k (aeval P.val p) := rfl

def edge_point (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((gen_element_of_index_schanuel_main_existence (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma scaled_frame_derivation_apply (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    edge_point P z p = ∑ j, z j * gen_element_of_index_schanuel_main_existence P (pderiv j p) := by
  simp [edge_point, smul_eq_mul]

lemma directional_derivative_leibniz_directional_derivative_presentation (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    edge_point P z (p * q) = gen_element_of_index_schanuel_main_existence P p * edge_point P z q + gen_element_of_index_schanuel_main_existence P q * edge_point P z p := by
  simp only [scaled_frame_derivation_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma relation_kills_evaluation (a : Fin n) : gen_element_of_index_schanuel_main_existence (k := k) P (P.relation a) = 0 := by
  simp [eval_at_apply]

lemma directional_derivative_vanishes_on_ideal_directional_derivative_presentation {z : Fin (n + 1) → k} (hz : ∀ a, edge_point P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : edge_point P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, directional_derivative_leibniz_directional_derivative_presentation, hz, relation_kills_evaluation]

lemma directional_derivative_well_defined_mod_ideal {z : Fin (n + 1) → k} (hz : ∀ a, edge_point P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    edge_point P z p = edge_point P z q := by
  have := directional_derivative_vanishes_on_ideal_directional_derivative_presentation P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def shift_deriv (z : Fin (n + 1) → k) (hz : ∀ a, edge_point P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := edge_point P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact directional_derivative_well_defined_mod_ideal P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact directional_derivative_well_defined_mod_ideal P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change edge_point P z (P.σ 1) = 0
    rw [directional_derivative_well_defined_mod_ideal P hz (q := 1) (by simp)]
    simp [scaled_frame_derivation_apply]
  leibniz' a b := by
    change edge_point P z (P.σ (a * b)) = a • edge_point P z (P.σ b) + b • edge_point P z (P.σ a)
    rw [directional_derivative_well_defined_mod_ideal P hz (q := P.σ a * P.σ b) (by simp), directional_derivative_leibniz_directional_derivative_presentation]
    simp [eval_at_apply, Algebra.smul_def]

lemma induced_derivation_on_generators (z : Fin (n + 1) → k) (hz : ∀ a, edge_point P z (P.relation a) = 0)
    (m : Fin (n + 1)) : shift_deriv P z hz (P.val m) = z m := by
  change edge_point P z (P.σ (P.val m)) = z m
  rw [directional_derivative_well_defined_mod_ideal P hz (q := MvPolynomial.X m) (by simp), scaled_frame_derivation_apply]
  simp [pderiv_X, Pi.single_apply]

lemma existence_nonzero_orthogonal_coefficient (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (jacobian_determinant_field_extension_valuation P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, edge_point P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have det_bound_divisibility : ((gen_element_of_index_schanuel_main_existence (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (gen_element_of_index_schanuel_main_existence (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, norm_nonneg_z, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 det_bound_divisibility
  refine ⟨z, norm_nonneg_z, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [scaled_frame_derivation_apply, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end directional_derivative_presentation

theorem directional_derivative_presentation : implies_scheme_function_field_main_construction_8 := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, norm_nonneg_z, -, hz⟩ := directional_derivative_presentation.existence_nonzero_orthogonal_coefficient P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 norm_nonneg_z
  obtain ⟨w, hw0, w_nonzero, hw⟩ := directional_derivative_presentation.existence_nonzero_orthogonal_coefficient P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨directional_derivative_presentation.shift_deriv P z hz, directional_derivative_presentation.shift_deriv P w hw, P.val j, P.val l, ?_⟩
  rw [directional_derivative_presentation.induced_derivation_on_generators, directional_derivative_presentation.induced_derivation_on_generators, directional_derivative_presentation.induced_derivation_on_generators, directional_derivative_presentation.induced_derivation_on_generators, w_nonzero,
    mul_zero]
  exact mul_ne_zero hj hl

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
