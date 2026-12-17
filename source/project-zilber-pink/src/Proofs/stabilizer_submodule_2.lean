import Mathlib
import Proofs.reindex_structure_transfer
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Module

section
variable {D E : data_bundle_almost_complex_lattice_automorphic} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def reindex_tuple {R : Type} (a : vec_2 E.n R) (i : Fin j) : vec_2 D.n R := fun k => a (e (i, k))

theorem reindex_tuple_roundtrip {R : Type} (a : vec_2 E.n R) : fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e (reindex_tuple e a) = a := funext fun k => by simp [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_tuple]
theorem eval_index_component {R : Type} (p : Fin j → vec_2 D.n R) : reindex_tuple e (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p) = p :=
  funext fun i => funext fun k => by simp [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_tuple]

theorem eval_mulVec_distributes (h : fast_growing_bounds_algebraic.U.product_dimension_structure e) (R : Type) [CommRing R] (a b : vec_2 E.n R) (i : Fin j) :
    reindex_tuple e (ad E.L R a *ᵥ b) i = ad D.L R (reindex_tuple e a i) *ᵥ reindex_tuple e b i := by
  have := h.1 R (reindex_tuple e a) (reindex_tuple e b)
  rw [reindex_tuple_roundtrip, reindex_tuple_roundtrip] at this
  rw [this, eval_index_component]

def eval_linear_map_ackermann_dominated_approximation (R : Type) [CommRing R] (i : Fin j) : vec_2 E.n R →ₗ[R] vec_2 D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem eval_linear_map_apply_ackermann_dominated_approximation (R : Type) [CommRing R] (i : Fin j) (a : vec_2 E.n R) : eval_linear_map_ackermann_dominated_approximation e R i a = reindex_tuple e a i := rfl
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
def stabilizer_submodule_ackermann_dominated_approximation (U : nat_le_mul_class D.n) : nat_le_mul_class D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem stabilizer_is_sub_ackermann_dominated_approximation (U : nat_le_mul_class D.n) : D.Sub (stabilizer_submodule_ackermann_dominated_approximation U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (twisted_discriminant x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem ad_stabilizer_membership {U : nat_le_mul_class D.n} {y₀ y : vec_2 D.n ℝ} (hN : D.compatible_tau_lie U y₀) (hy : y ∈ D.shifted_set U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, ad_additive_adjoint_structure_constants, add_mulVec]
  exact (real_span_lie U).add_mem (hN.2.2 x hx) (sub_implies_lie_sub hN.2.1 _ hy.2 _ (coe_mem_real_span hx))

theorem normalized_preservation {U : nat_le_mul_class D.n} {y₀ y : vec_2 D.n ℝ} (hN : D.compatible_tau_lie U y₀) (hy : y ∈ D.shifted_set U y₀) : D.compatible_tau_lie U y :=
  ⟨hy.1, hN.2.1, ad_stabilizer_membership hN hy⟩

theorem rational_linear_map_stabilizer {U : nat_le_mul_class D.n} {y₀ y : vec_2 D.n ℝ} (hN : D.compatible_tau_lie U y₀) (hy : y ∈ D.shifted_set U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ stabilizer_submodule_ackermann_dominated_approximation U := fun u hu => by
  rw [← ad_map_linear_eq]
  exact toR_mem_span_toR.1 (ad_stabilizer_membership hN hy u hu) φ

theorem element_in_span_ackermann_dominated_approximation {y : vec_2 D.n ℝ} : y ∈ real_span_lie (D.minimal_sub_object y) := mem_real_span_sInf.2 fun _ h => h.2

theorem is_sub (y : vec_2 D.n ℝ) : D.Sub (D.minimal_sub_object y) := sub_sInf fun _ h => h.1

theorem maps_span_to {V : nat_le_mul_class D.n} {w : vec_2 D.n ℝ} (h : w ∈ real_span_lie V) : unit_conjugate w ∈ cons_bit V :=
  lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem pm_mulVec_identity {y w : vec_2 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ unit_conjugate w = (2 : ℂ)⁻¹ • (Complex.I • unit_conjugate (ad D.L ℝ y *ᵥ w) + unit_conjugate w) := by
  have h1 : D.embed_right_real y *ᵥ unit_conjugate w = unit_conjugate (ad D.L ℝ y *ᵥ w) := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]
  have h2 : D.embed_right_real y *ᵥ unit_conjugate (ad D.L ℝ y *ᵥ w) = - unit_conjugate w := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ad_y_squared_neg_one hy hw]; funext k; simp [unit_conjugate]
  rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem pm_mulVec_in {V : nat_le_mul_class D.n} {y w : vec_2 D.n ℝ} (hV : D.compatible_tau_lie V y) (hw : w ∈ real_span_lie V ⊓ D.pp y) : D.pm y *ᵥ unit_conjugate w ∈ cons_bit V := by
  rw [pm_mulVec_identity hV.1 hw.2]
  exact (cons_bit V).smul_mem _ ((cons_bit V).add_mem ((cons_bit V).smul_mem _ (maps_span_to (ad_real_span_closure hV.2.2 w hw.1))) (maps_span_to hw.1))

theorem pm_mulVec_injective_ackermann_dominated_approximation {y w : vec_2 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ unit_conjugate w = 0) : w = 0 := by
  rw [pm_mulVec_identity hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [unit_conjugate] using this

theorem finrank_bound_pm_action {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} (hV : D.compatible_tau_lie V y) {S : Submodule ℂ (vec_2 D.n ℂ)}
    (hS : ∀ w ∈ real_span_lie V ⊓ D.pp y, D.pm y *ᵥ unit_conjugate w ∈ S) : finrank ℝ ↥(real_span_lie V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ unit_conjugate w := fun _ => rfl
  let f : ↥(real_span_lie V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (real_span_lie V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (pm_mulVec_injective_ackermann_dominated_approximation hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (vec_2 D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : data_bundle_almost_complex_lattice_automorphic} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def lattice_intersection_def (U : nat_le_mul_class D.n) (p : Fin j → vec_2 D.n ℝ) : nat_le_mul_class E.n :=
  (⨅ i, ((D.minimal_sub_object (p i) ⊓ stabilizer_submodule_ackermann_dominated_approximation U).comap (eval_linear_map_ackermann_dominated_approximation e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (eval_linear_map_ackermann_dominated_approximation e ℚ i - eval_linear_map_ackermann_dominated_approximation e ℚ i')

theorem lattice_membership_iff {U : nat_le_mul_class D.n} {p : Fin j → vec_2 D.n ℝ} {a : vec_2 E.n ℚ} : a ∈ lattice_intersection_def e U p ↔
    (∀ i, reindex_tuple e a i ∈ D.minimal_sub_object (p i) ∧ reindex_tuple e a i ∈ stabilizer_submodule_ackermann_dominated_approximation U) ∧ ∀ i i', reindex_tuple e a i - reindex_tuple e a i' ∈ U := by
  simp only [lattice_intersection_def, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, eval_linear_map_apply_ackermann_dominated_approximation]

theorem lattice_is_submodule (hP : fast_growing_bounds_algebraic.U.product_dimension_structure e) (U : nat_le_mul_class D.n) (p : Fin j → vec_2 D.n ℝ) : E.Sub (lattice_intersection_def e U p) := by
  intro a ha b hb
  rw [lattice_membership_iff] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [eval_mulVec_distributes e hP]
  · exact ⟨is_sub _ _ (ha.1 i).1 _ (hb.1 i).1, stabilizer_is_sub_ackermann_dominated_approximation U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (reindex_tuple e a i) *ᵥ reindex_tuple e b i - ad D.L ℚ (reindex_tuple e a i') *ᵥ reindex_tuple e b i' =
        ad D.L ℚ (reindex_tuple e a i - reindex_tuple e a i') *ᵥ reindex_tuple e b i + ad D.L ℚ (reindex_tuple e a i') *ᵥ (reindex_tuple e b i - reindex_tuple e b i') := by
      rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
    rw [e1, ad_antisymmetric_simultaneous_diagonalization_lie (reindex_tuple e a i - reindex_tuple e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem affine_map_in_span {U : nat_le_mul_class D.n} {y₀ : vec_2 D.n ℝ} {p : Fin j → vec_2 D.n ℝ} (hN : D.compatible_tau_lie U y₀) (hw : ∀ i, p i ∈ D.shifted_set U y₀) :
    fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ real_span_lie (lattice_intersection_def e U p) := by
  refine toR_mem_span_toR.2 fun φ => (lattice_membership_iff e).2 ?_
  have s : ∀ i, reindex_tuple e (φ ∘ fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p) i = φ ∘ p i := fun i => by
    funext k; simp [reindex_tuple, fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing]
  simp only [s]
  refine ⟨fun i => ⟨toR_mem_span_toR.1 element_in_span_ackermann_dominated_approximation φ, rational_linear_map_stabilizer hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ real_span_lie U := by
    have := (real_span_lie U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := toR_mem_span_toR.1 m φ
  convert this using 1
  funext k; simp

theorem finrank_bound_ackermann_dominated_approximation (hP : fast_growing_bounds_algebraic.U.product_dimension_structure e) (hj : 0 < j) {U : nat_le_mul_class D.n} {y₀ : vec_2 D.n ℝ} {p : Fin j → vec_2 D.n ℝ}
    (hN : D.compatible_tau_lie U y₀) (hw : ∀ i, p i ∈ D.shifted_set U y₀) :
    finrank ℝ ↥(real_span_lie (lattice_intersection_def e U p) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(real_span_lie (U ⊓ D.minimal_sub_object (p i)) ⊓ D.pp (p i)) := by
  set W := real_span_lie (lattice_intersection_def e U p) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] vec_2 D.n ℝ := (eval_linear_map_ackermann_dominated_approximation e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, reindex_tuple e w.1.1 i ∈ real_span_lie (U ⊓ D.minimal_sub_object (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : reindex_tuple e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine toR_mem_span_toR.2 fun φ => ?_
      have m := (lattice_membership_iff e).1 (toR_mem_span_toR.1 w.1.2.1 φ)
      have z : reindex_tuple e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ reindex_tuple e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨reindex_tuple e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [eval_mulVec_distributes e hP, eval_index_component]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(real_span_lie (U ⊓ D.minimal_sub_object (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((eval_linear_map_ackermann_dominated_approximation e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, reindex_tuple e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← reindex_tuple_roundtrip e w.1.1]; funext k; simp [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem slice_dimension_bound_from_span : fast_growing_bounds_algebraic.U.ultrafilter_limit_structure_probabilistic_independence_bounds_3 := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(real_span_lie (E.minimal_sub_object (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (real_span_lie (E.minimal_sub_object (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.minimal_sub_object (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p) ≤ lattice_intersection_def e U p := sInf_le ⟨lattice_is_submodule e hP U p, affine_map_in_span e hN hw⟩
    have a1 : finrank ℝ ↥(real_span_lie (E.minimal_sub_object (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ≤
        finrank ℝ ↥(real_span_lie (lattice_intersection_def e U p) ⊓ E.pp (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (real_span_mono.2 hmt))
    have a2 := finrank_bound_ackermann_dominated_approximation e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(real_span_lie (U ⊓ D.minimal_sub_object (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.minimal_sub_object (p i)) (p i)) := fun i => by
      have hV : D.compatible_tau_lie (U ⊓ D.minimal_sub_object (p i)) (p i) := inter_simultaneous_diagonalization_lie (normalized_preservation hN (hw i)) (strong_implies_weak_condition (projection_satisfies_relation (hw i).1))
      refine finrank_bound_pm_action hV fun w hw' => ?_
      have m := pm_mulVec_in hV hw'
      rw [complex_span_inf] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨unit_conjugate w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨unit_conjugate w, rfl⟩⟩⟩
    have a_le_t_minus_invR_times_J_with_Q := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at a_le_t_minus_invR_times_J_with_Q
    omega

end fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
