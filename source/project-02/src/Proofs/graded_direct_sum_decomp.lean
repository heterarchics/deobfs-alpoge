import Proofs.scheme_ideal_approximation

noncomputable section

open DirectSum HomogeneousLocalization bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.graded_ring_localization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def span_of_y (Y : auxiliary_polynomial_system_height_bound_transcendence k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev graded_direct_sum_type (Y : auxiliary_polynomial_system_height_bound_transcendence k K) : Type := ⨁ d : ℕ, ↥(span_of_y Y ^ d)

def limit_value_degree_bound (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (d : ℕ) : Submodule k (graded_direct_sum_type Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(span_of_y Y ^ d)) d)

variable (Y : auxiliary_polynomial_system_height_bound_transcendence k K)

lemma direct_sum_of_mem_component (d : ℕ) (v : ↥(span_of_y Y ^ d)) : DirectSum.of _ d v ∈ limit_value_degree_bound Y d :=
  ⟨v, rfl⟩

instance graded_component_mul_mem : SetLike.GradedMonoid (limit_value_degree_bound Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(span_of_y Y ^ d)) a b).symm⟩

def mv_poly_decompose_const_and_var0 : graded_direct_sum_type Y →+ ⨁ d, limit_value_degree_bound Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(limit_value_degree_bound Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(span_of_y Y ^ d)) d)).toAddMonoidHom

lemma graded_decompose_of_injection (d : ℕ) (v : ↥(span_of_y Y ^ d)) :
    mv_poly_decompose_const_and_var0 Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(limit_value_degree_bound Y d)) d ⟨_, direct_sum_of_mem_component Y d v⟩ := by
  simp [mv_poly_decompose_const_and_var0]
  rfl

instance graded_decomposition_instance : DirectSum.Decomposition (limit_value_degree_bound Y) where
  decompose' := mv_poly_decompose_const_and_var0 Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [graded_decompose_of_injection]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact graded_decompose_of_injection Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance graded_ring_instance : GradedRing (limit_value_degree_bound Y) where

lemma exists_direct_sum_of_mem_degree_component {d : ℕ} {a : graded_direct_sum_type Y} (ha : a ∈ limit_value_degree_bound Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def gen_element_of_index_schanuel_main_existence : graded_direct_sum_type Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => span_of_y Y ^ d)

@[simp] lemma graded_algebra_map_of_component (d : ℕ) (v : ↥(span_of_y Y ^ d)) : gen_element_of_index_schanuel_main_existence Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma graded_algebra_map_injective_on_component {d : ℕ} {a : graded_direct_sum_type Y} (ha : a ∈ limit_value_degree_bound Y d) (h : gen_element_of_index_schanuel_main_existence Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_mem_degree_component Y ha
  rw [graded_algebra_map_of_component] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma x_b_in_degree_one (b : Fin (Y.M + 1)) : Y.x b ∈ span_of_y Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def mv_polynomial_var_image (b : Fin (Y.M + 1)) : graded_direct_sum_type Y := DirectSum.of _ 1 ⟨Y.x b, x_b_in_degree_one Y b⟩

lemma xi_l_in_extended_set (b : Fin (Y.M + 1)) : mv_polynomial_var_image Y b ∈ limit_value_degree_bound Y 1 := direct_sum_of_mem_component Y 1 _

@[simp] lemma graded_map_embedded_generator (b : Fin (Y.M + 1)) : gen_element_of_index_schanuel_main_existence Y (mv_polynomial_var_image Y b) = Y.x b := graded_algebra_map_of_component Y 1 _

end bounded_height_framework.main_multivariable_approximation.graded_ring_localization
