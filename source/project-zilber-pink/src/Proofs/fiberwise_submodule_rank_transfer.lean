import Proofs.coprod_block_matrix

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.B
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def unit_l_adic_element (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem fin_n_vector (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem rank_bound_via_projections [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := fin_n_vector S f
  have e2 := fin_n_vector S p
  have g_inverse_lipschitz := fin_n_vector (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have eventually_property_c_at_top := (S.map p).finrank_le
  have bounded_height_and_index_main_implication := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have nonzero_weight_existence_main_implication_chains_2 := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at nonzero_weight_existence_main_implication_chains_2
  omega
end

variable {E F : data_bundle_almost_complex_lattice_automorphic} {q : (Fin j → vec_2 E.n ℚ) →ₗ[ℚ] vec_2 F.n ℚ} {t : (Fin j → vec_2 E.n ℝ) →ₗ[ℝ] vec_2 F.n ℝ} {y : Fin j → vec_2 E.n ℝ}
theorem ad_single_eq_basis {R : Type} [CommRing R] (y : Fin j → vec_2 E.n R) (i : Fin j) (b : vec_2 E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem ad_stability_of_subspace {U : nat_le_mul_class E.n} {y : vec_2 E.n ℝ} (h : E.compatible_tau_lie U y) : ∀ a ∈ E.minimal_sub_object y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : nat_le_mul_class E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.minimal_sub_object y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, toR_mem_span_toR.2 fun φ u v => ad_map_linear_eq φ y u ▸ toR_mem_span_toR.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (twisted_discriminant x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure transfer_structure_linear_algebra_transfer : Prop where
  inj : Function.Injective t
  trace_of_triple_product : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  commutator_x : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  int_to_rat_coe : ∀ a, int_to_rat_coe (q a) = t fun i => int_to_rat_coe (a i)
variable (h : transfer_structure_linear_algebra_transfer q t)
include h
theorem transfer_structure_linear_algebra_transfer.box_sum_over_finite_set {U : nat_le_mul_class F.n} (o : F.compatible_tau_lie U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.compatible_tau_lie k (y i) ∧ ∀ w, w ∈ real_span_lie k ↔ t (Pi.single i w) ∈ real_span_lie U := by
  have e : ∀ w, w ∈ real_span_lie (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => vec_2 E.n ℚ) i)) ↔ t (Pi.single i w) ∈ real_span_lie U := fun w => by
    rw [toR_mem_span_toR, toR_mem_span_toR]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : vec_2 E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.trace_of_triple_product, ad_single_eq_basis, Pi.single_eq_same] at this
  · rw [← ad_single_eq_basis, ← h.commutator_x]
    exact ad_real_span_closure o.2.2 _ ((e _).1 (coe_mem_real_span u))
theorem transfer_structure_linear_algebra_transfer.up {U : nat_le_mul_class E.n} (o : ∀ i, E.compatible_tau_lie U (y i)) (d : ∀ i k, y i - y k ∈ real_span_lie U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.product_height (U ⊓ E.minimal_sub_object (y i)) (y i) := by
  have a := fun i => projection_satisfies_relation (o i).1
  have matrix_right_inverse : F.minimal_sub_object (t y) ≤ (unit_l_adic_element (fun i => E.minimal_sub_object (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.trace_of_triple_product b c).symm⟩
    have := sub_mem (ad_stability_of_subspace (o k) _ (u k).1 _ ((v i).2 k)) (ad_stability_of_subspace (o i) _ (v i).1 _ ((u i).2 k))
    rwa [ad_antisymmetric_simultaneous_diagonalization_lie (c i), ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    toR_mem_span_toR.2 fun φ => ⟨_, fun i => ⟨toR_mem_span_toR.1 (a i).2.2 φ, fun k => by
      convert toR_mem_span_toR.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have matrix_left_inverse : real_span_lie (F.minimal_sub_object (t y)) ≤ (unit_l_adic_element (fun i => real_span_lie (E.minimal_sub_object (y i))) (real_span_lie U)).map t := real_span_le_iff.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := matrix_right_inverse u
    refine ⟨_, fun i => ⟨coe_mem_real_span (v i).1, fun k => ?_⟩, (h.int_to_rat_coe b).symm⟩
    convert coe_mem_real_span ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := rank_bound_via_projections ((real_span_lie (F.minimal_sub_object (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => real_span_lie (U ⊓ E.minimal_sub_object (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := matrix_left_inverse u.1
      obtain rfl := h.inj e
      have s := ad_y_squared_neg_one m u.2
      rw [h.commutator_x, h.commutator_x, ← map_neg] at s
      refine ⟨real_span_inf.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (matrix_left_inverse.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrank_meet_eq_double_dim (strong_implies_weak_condition (projection_satisfies_relation m)), Finset.sum_congr rfl fun i _ => finrank_meet_eq_double_dim (inter_simultaneous_diagonalization_lie (o i) (strong_implies_weak_condition (a i))), ← Finset.mul_sum] at this
  rw [data_bundle_almost_complex_lattice_automorphic.sd]
  omega
omit h
open augmented_filter_structure in
theorem rank_inequality_intersection {g r : ℕ} {B : augmented_filter_structure g} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (d : submodule_correspondence_property) (y : full_theorem_hypotheses) {l : B.L r} {x : B.P r} {𝔲} (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : compatible_tau_lie l x) :
    B.E.product_height (p_lifts_to_ring l ⊓ B.E.minimal_sub_object (B.shifted_value x)) (B.shifted_value x) ≤ B.E.product_height (p_lifts_to_ring (l ⊓ combined_lie_algebra 𝔲 x)) (B.shifted_value x) := by
  have m : compatible_tau_lie (combined_lie_algebra 𝔲 x) x := ⟨(holds_for_section a s h.1.1).top_divides_y0 a.l, strong_implies_weak_condition (projection_satisfies_relation h.2.1)⟩
  obtain ⟨n, e⟩ := inf_fiber_intersection a h m
  obtain ⟨g1, g2, -⟩ := E_fiber_correspondence a d n
  refine ((y.galois_gl_finite_fiber_3 _ _ _ (inter_simultaneous_diagonalization_lie (E_fiber_correspondence a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := coprod_map_surjective B.e v
  have w := ((B.prod_card_bound.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := surjective_lift_with_fiber_property a d h.1.1 w
  have c := (left_inclusion_is_embedding B.prod_card_bound).minimal_sub_object (y := B.shifted_value x) (compose_inl_eq_pi (x := x) ▸ pi_in_X h.1.1)
  rw [compose_inl_eq_pi, ← section_eq_pi a d s h.1.1] at c
  obtain ⟨u1, double_submodule_via_product⟩ := real_span_inf.le u.2
  have w_of_EE_identity := mem_comap_iff_comp.1 (real_span_inf.le u1).2
  have w_of_WEx_identity := mem_comap_iff_comp.1 (real_span_mono.2 c double_submodule_via_product)
  rw [Pi.sub_comp, compose_inl_eq_pi, projection_recovery] at w_of_EE_identity w_of_WEx_identity
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, w_of_EE_identity⟩, u.1, (real_span_inf.le u1).1⟩, k _ m.1 ⟨w, w_of_WEx_identity⟩, u.1, double_submodule_via_product⟩)
end diophantine_approximation_bounds_7.B
