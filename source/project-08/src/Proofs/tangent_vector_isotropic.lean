module
public import Proofs.isotropic_vectors_mod_p

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Matrix

namespace isotropic_vectors_exist

variable {p : ℕ} [Fact p.Prime]

def tangent_vector_triple (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem two_ne_zero_mod_p_tangent_vector_properties (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem tangent_vector_isotropic {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    tangent_vector_triple a b t ⬝ᵥ tangent_vector_triple a b t = 0 := by
  simp only [tangent_vector_triple, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem no_simultaneous_vanishing {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem tangent_vector_nonzero (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    tangent_vector_triple a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [tangent_vector_triple] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [tangent_vector_triple] using congrFun h 2
  have module_hom : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact no_simultaneous_vanishing hab ((mul_eq_zero.mp module_hom).resolve_left (two_ne_zero_mod_p_tangent_vector_properties hp)) h2

theorem tangent_vectors_linearly_independent (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (h_norm_sq_nonneg : t ≠ t') (c : ZMod p) : tangent_vector_triple a b t' ≠ c • tangent_vector_triple a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [tangent_vector_triple] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [tangent_vector_triple] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [tangent_vector_triple] using congrFun h 2
  have htwo := two_ne_zero_mod_p_tangent_vector_properties hp
  have hm : a + b * t' = c * (a + b * t) := by
    have module_hom : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp module_hom).resolve_left htwo)
  have preservation : c * (a + b * t) = 0 := by
    have c_lt_two_pow : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have double_product_zero : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp c_lt_two_pow).resolve_right (sub_ne_zero.mpr h_norm_sq_nonneg.symm)
    exact (mul_eq_zero.mp double_product_zero).resolve_left htwo
  rcases mul_eq_zero.mp preservation with hc | hm0
  · exact tangent_vector_nonzero hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, preservation]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have corollary_Q : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr h_norm_sq_nonneg.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * corollary_Q
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * corollary_Q
    exact neg_ne_zero.mpr one_ne_zero h

end isotropic_vectors_exist

theorem namespace_modular_forms_eisenstein_galois : isotropic_vectors_exist := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨isotropic_vectors_exist.tangent_vector_triple a b,
    fun t => ⟨isotropic_vectors_exist.tangent_vector_nonzero hp hab t, isotropic_vectors_exist.tangent_vector_isotropic hab t⟩,
    fun t t' c h_norm_sq_nonneg => isotropic_vectors_exist.tangent_vectors_linearly_independent hp hab h_norm_sq_nonneg c⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
