module
public import Proofs.dual_number_tangent_space

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace dual_number_derivation_lift_2
open MvPolynomial TrivSqZeroExt addition_law_exists
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def dual_number_derivation_lift (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dual_number_alg_hom_of_derivation (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def dual_number_derivation_lift_second (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dual_number_alg_hom_of_derivation ((derivation_to_dual_number_hom_dual_number_tangent_space D').comp (fstHom k L L)) (fun u => derivation_to_dual_number_hom_dual_number_tangent_space D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_lift_commutes_inl (D : Derivation k L L) :
    (dual_number_derivation_lift D).comp (inlAlgHom k L L) = (iterated_ultrafilter_prod L).comp (derivation_to_dual_number_hom_dual_number_tangent_space D) :=
  AlgHom.ext fun t => by ext <;> simp [dual_number_derivation_lift, dual_number_inclusion_explicit, dual_number_alg_hom_apply_dual_number_tangent_space, derivation_dual_hom_apply]

theorem second_dual_number_lift_commutes_inl (D' : Derivation k L L) :
    (dual_number_derivation_lift_second D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (derivation_to_dual_number_hom_dual_number_tangent_space D') :=
  AlgHom.ext fun t => by ext <;> simp [dual_number_derivation_lift_second, dual_number_alg_hom_apply_dual_number_tangent_space, derivation_dual_hom_apply]

theorem inl_composition_identity :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (iterated_ultrafilter_prod L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [dual_number_inclusion_explicit]

end dual_number_derivation_lift_2

open MvPolynomial TrivSqZeroExt addition_law_exists dual_number_derivation_lift_2 in
theorem dual_number_derivation_framework : dual_number_derivation_lift_2 := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb h_fun_eq a D D'
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous hb hxb h_fun_eq
  have homogeneous_component_preserved_under_move : ∀ D : Derivation k L L, T.solution_point_data (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.divisibility_condition_sigma_equiv _ hP) (T.divisibility_condition_sigma_equiv _ hP)
  have hQ' : T.solution_point_data (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P)) b
      fun l => inl (derivation_to_dual_number_hom_dual_number_tangent_space D' (x l)) := T.divisibility_condition_sigma_equiv _ (T.divisibility_condition_sigma_equiv _ hP)
  have hP1 : T.solution_point_data (T.map (dual_number_derivation_lift D) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P)) b
      fun l => inl (derivation_to_dual_number_hom_dual_number_tangent_space D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (T.divisibility_condition_sigma_equiv _ hP)) (by funext l; ext <;> simp [dual_number_derivation_lift, dual_number_alg_hom_apply_dual_number_tangent_space, derivation_dual_hom_apply])
  have hP2 : T.solution_point_data (T.map (dual_number_derivation_lift_second D') (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P)) b
      fun l => inl (derivation_to_dual_number_hom_dual_number_tangent_space D' (x l)) + inr (derivation_to_dual_number_hom_dual_number_tangent_space D' (D (x l))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (T.divisibility_condition_sigma_equiv _ hP)) (by funext l; ext <;> simp [dual_number_derivation_lift_second, dual_number_alg_hom_apply_dual_number_tangent_space, derivation_dual_hom_apply])
  have h12 := has_root_sub_dual_number T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.solution_point_data (T.map (swap L) (T.map (dual_number_derivation_lift D) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (T.divisibility_condition_sigma_equiv _ (homogeneous_component_preserved_under_move D')))
      (by funext a; ext <;> simp [dual_number_swap_explicit, dual_number_derivation_lift, dual_number_alg_hom_apply_dual_number_tangent_space, algebraMap_eq_inl'])
  have hX2 : T.solution_point_data (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (T.divisibility_condition_sigma_equiv _ (homogeneous_component_preserved_under_move D'))) (by funext a; ext <;> simp [dual_number_swap_explicit, algebraMap_eq_inl'])
  have congruence_symmetric_2 := taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv (swap L) (has_root_sub_dual_number T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [dual_number_swap_explicit, algebraMap_eq_inl'])
  rw [map_sub, taylor_map_composition T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [dual_number_swap_explicit]),
    taylor_map_composition T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [dual_number_swap_explicit]), T.map_id,
    T.map_id] at congruence_symmetric_2
  have h_x_cubed_le : T.solution_point_data (T.map (dual_number_derivation_lift_second D') (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (homogeneous_component_preserved_under_move D))
      (by funext a; ext <;> simp [dual_number_derivation_lift_second, dual_number_alg_hom_apply_dual_number_tangent_space, derivation_dual_hom_apply, algebraMap_eq_inl'])
  have four_a_sq_bound : T.solution_point_data (T.map (iterated_ultrafilter_prod L) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ (homogeneous_component_preserved_under_move D)) (by funext a; ext <;> simp [dual_number_inclusion_explicit, algebraMap_eq_inl'])
  have hV := has_root_sub_dual_number T h0 ht congruence_symmetric_2 (has_root_sub_dual_number T h0 ht h_x_cubed_le four_a_sq_bound)
  have e1 : T.map (dual_number_derivation_lift D) (T.map (inlAlgHom k L L) P) = T.map (iterated_ultrafilter_prod L) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P) := by
    rw [T.map_map, T.map_map, dual_number_lift_commutes_inl]
  have e2 : T.map (dual_number_derivation_lift_second D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P) := by
    rw [T.map_map, T.map_map, second_dual_number_lift_commutes_inl]
  have eval_one_neg_three_sum_twelve : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (iterated_ultrafilter_prod L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, inl_composition_identity]
  have h_cone_admissibility : T.map (dual_number_derivation_lift D) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P - T.map (inlAlgHom k L L) P) -
      (T.map (dual_number_derivation_lift_second D') (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P) -
        T.map (iterated_ultrafilter_prod L) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P)) =
      T.map (dual_number_derivation_lift D) (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D') P) - T.map (dual_number_derivation_lift_second D') (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P) := by
    simp only [map_sub, e1, e2, eval_one_neg_three_sum_twelve]; abel
  rw [h_cone_admissibility] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (taylor_coefficient_uniqueness_dual_number_tangent_space T hV h12) a)
  simp only [aeval_commutes_alg_hom] at key
  simp [derivation_dual_hom_apply, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end valuation_height_bounds_3.derivation_height_main
