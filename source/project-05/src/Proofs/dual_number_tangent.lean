module
public import Proofs.dual_number_tangent_space

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.addition_law_exists
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

def dual_number_dual_number_alg_hom (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dual_number_alg_hom_of_derivation ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_dual_number_alg_hom_spec (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    dual_number_dual_number_alg_hom (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def dual_number_retraction_alg_hom (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dual_number_alg_hom_of_derivation ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_retraction_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    dual_number_retraction_alg_hom (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem tangent_space_zero_from_base {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.extended_graph_type (0 : T.tree_truncation_data k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.tree_truncation_data (DualNumber R)} (h : T.extended_graph_type P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  unique_solution_of_truncated_system T h (taylor_coefficient_zero_polynomial_base_change T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem tangent_space_basis_from_zero {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.extended_graph_type (0 : T.tree_truncation_data k) o e) : T.dual_number_addition_condition o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (loc_aux_poly_for_sigma R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have h_z_nonneg : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, taylor_map_composition T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      taylor_map_composition T (loc_aux_poly_for_sigma R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dual_number_inclusion_explicit])]
    rw [tangent_space_zero_from_base T h0 (taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := has_root_lift_surjective_alg_hom T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => triv_sq_zero_ext_nilpotent_of_fst_zero hs) Z ⟨_, h_z_nonneg ▸ hQ⟩
  have h1 := taylor_coefficient_uniqueness_dual_number_tangent_space T (h_z_nonneg ▸ T.divisibility_condition_sigma_equiv _ hz) hQ
  have jac_det_field : T.map (dual_number_dual_number_alg_hom R) Z = P := by
    rw [map_add, taylor_map_composition T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dual_number_inclusion_explicit, dual_number_dual_number_alg_hom_spec]),
      T.map_id, taylor_map_composition T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dual_number_dual_number_alg_hom_spec])]
    rw [tangent_space_zero_from_base T h0 (taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := taylor_coefficient_uniqueness_dual_number_tangent_space T (jac_det_field ▸ T.divisibility_condition_sigma_equiv _ hz) hP
  have hZ2 : T.map (dual_number_retraction_alg_hom R) Z = P + Q := by
    rw [map_add, taylor_map_composition T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dual_number_inclusion_explicit, dual_number_retraction_apply]),
      taylor_map_composition T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dual_number_retraction_apply]), T.map_id, T.map_id]
  refine taylor_coefficient_substitution T (hZ2 ▸ T.divisibility_condition_sigma_equiv _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have pair_zero_eq_encode_decode_state : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [dual_number_dual_number_alg_hom_spec] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [dual_number_dual_number_alg_hom_spec] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [dual_number_retraction_apply, pair_zero_eq_encode_decode_state]
  · simp [dual_number_retraction_apply, f1, f2, add_comm]

end valuation_height_bounds_4.derivation_height_main.addition_law_exists
