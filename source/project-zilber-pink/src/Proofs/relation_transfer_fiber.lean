import Proofs.derivation_transfer_map
import Proofs.integral_closure_localization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Filter Topology
open evaluation_subspace (subspace_data_structure lie_subalgebra_carrier_condition matroid_isomorphism differential_matrix_data submodule_extension_structure ad_equivariance jacobian_criterion_2 transfer_property_frame_derivation_lift)
theorem relation_transfer_along_injective_ring_map {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : subspace_data_structure A N n} {P' : subspace_data_structure A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : sq_matrix N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.equivalence_conditions (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.equivalence_conditions φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => map_sum_smul_commutes ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, ring_hom_map_matVec_mul, ← h.lie.2]
    exact congrArg _ (map_sum_smul_commutes ψ x fun i => (P.c i).map φ)
  · rw [ring_hom_map_matVec_mul, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, ring_hom_map_matVec_mul]
    exact h.to_module_map
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, subspace_data_structure.derivation_image, map_sum_smul_commutes,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem extend_by_default (de : ring_homomorphism_transfer) (int_weight_to_lie : noetherian_etale_regular_tuple_property) (cl : p_adic_completion_uniqueness) (co : jacobian_criterion_2) (monomial_to_poly : transfer_property_frame_derivation_lift) : uniqueness_compatibility_property := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' h_complexity_nn h'
  refine ⟨((cl p _ _ _ Fact.out δ'.to_onnf_abbrev).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.exists_compl_x, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (h_complexity_nn r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := lift_to_extended_index δ' de co A
  have c' : ∀ d, differential_matrix_data (W.P δ'.j) ((ι.comp h_complexity_nn).comp δ'.φ) (δ'.g.map (ι.comp h_complexity_nn)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.over_preserves_membership h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp h_complexity_nn := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, double_poly_map⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.left_right_mul.le x.2⟩
    have f : (ι.comp h_complexity_nn).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.left_right_mul.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (quaternion_structure.etale_and_subring int_weight_to_lie A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : sq_matrix s.N δ.S := of fun x y => ⟨_, (double_poly_map x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (double_poly_map x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := map_transfer_residue_etale_existence_2 ι δ.iso.1
    have g' := map_transfer_residue_etale_existence_2 (ι.comp h_complexity_nn) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := monomial_to_poly s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (transfer_residue_etale_existence (ι.comp δ.φ) (A.etale_and_subring δ.j).2.2.1)
      (relation_transfer_along_injective_ring_map δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (slice_u δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.etale_and_subring δ.j).2.2.2.1, ((A.etale_and_subring δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => positive_definite_preserved_by _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (slice_u (ι.comp δ.lam) (a.d i))), one_le_I_one, one_le_two_pow_nat, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.shift_le_x ((x.comp η).comp ι') (transpose_2 α y) := fun z => (A.pull d α k y t.lift_zero_mem _ _).1
      ((congrArg (fun r => W.set_indicator_representation y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.lift_zero_mem (δ.left_right_mul.le.trans t.le) (δ'.left_right_mul.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (orbit_embedding v x) from Matrix.ext fun i j => (s1 i j).is_lift_unique (t (c i j))]
    have := congrArg (·.map (orbit_embedding v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp h_complexity_nn) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp h_complexity_nn))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', h_rank_log_bound, h_property_5, h_poly_witness, g', full_step_window_eq, property_iff_under_adjoin, nonvanishing_specialization_derivation_wronskian_galois_invariance⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.etale_and_subring δ.j).2.1 (transfer_residue_etale_existence (ι.comp δ.φ) (A.etale_and_subring δ.j).2.2.1) _ (map_transfer_residue_etale_existence_2 ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp h_complexity_nn).comp (h_poly_witness.comp (Subring.inclusion h_rank_log_bound.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [one_integral_extension_automorphism]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [hom_identity_action, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
