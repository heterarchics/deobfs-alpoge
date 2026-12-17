import Mathlib
import Proofs.cross_product_omega_span
import Proofs.add_valuation_conversion
import Proofs.injective_fderiv_property

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem prop_on_basis_implies_all (P : (Fin 3 → C) → Prop) (height_sum_bound_root_of_unity_height : ∀ p q, P p → P q → P (p + q))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact height_sum_bound_root_of_unity_height _ _ (height_sum_bound_root_of_unity_height _ _ (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h0) (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h1)) (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h2)

theorem cross_product_zero_left_cross_product_brilinear_form (p : Fin 3 → C) : single_element p 0 = 0 := by
  ext j; fin_cases j <;> simp [single_element]

theorem cross_product_zero_right_cross_product_brilinear_form (p : Fin 3 → C) : single_element 0 p = 0 := by
  ext j; fin_cases j <;> simp [single_element]

theorem cross_product_e1_e2_cross_product_brilinear_form : single_element (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [single_element]

theorem cross_product_half_e1_e3 : (1 / 2 : C) • single_element (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [single_element]

theorem neg_cross_product_e3_e2 : (-1 : C) • single_element (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [single_element]

theorem neg_half_cross_product_e3_e1 : (-1 / 2 : C) • single_element (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [single_element]

theorem prop_with_cross_product_implies_all (P : (Fin 3 → C) → Prop) (height_sum_bound_root_of_unity_height : ∀ p q, P p → P q → P (p + q))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : C) p, P p → P (t • p)) (commutator_in_r : ∀ r p, P p → P (single_element r p)) (p : Fin 3 → C)
    (hp : P p) (kernel_nonzero : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply kernel_nonzero; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hp
      · have e : ((p 1)⁻¹ : C) • single_element ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [single_element, h1, h2]
        rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • single_element ![1, 0, 0] (single_element ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [single_element] <;> field_simp
      rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ (commutator_in_r _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← neg_half_cross_product_e3_e1]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ he0)
  have e2_intertwining : P ![0, 0, 1] := by
    rw [← neg_cross_product_e3_e2]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ he1)
  exact prop_on_basis_implies_all P height_sum_bound_root_of_unity_height aeval_scaling_homogeneous_norm_and_integral_dependence he0 he1 e2_intertwining

variable {ι : Type}

theorem submodule_linear_equiv_existence (h : Submodule C (ι → Fin 3 → C)) (commutator_in_r : ∀ u ∈ h, ∀ v ∈ h, pointwise_cross_product_derivation_bracket_main_results u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (existence_of_differentiable_determinant_function : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (single_element p q) = single_element (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := existence_of_differentiable_determinant_function _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have h_surjective_12 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, pow_le_t⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, pow_le_t]⟩
  have h_injective_10 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surjective_12
  have hbij : Function.Bijective L := ⟨h_injective_10, h_surjective_12⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (commutator_in_r _ (hFg p) _ (hFg q))
    simp only [pointwise_cross_product_derivation_bracket_main_results, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem submodule_is_top_cross_product_brilinear_form [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (commutator_in_r : ∀ u ∈ h, ∀ v ∈ h, pointwise_cross_product_derivation_bracket_main_results u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have transitive_from_structure : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, h_u_bound, h_u0_2⟩ := hN a b hab
    refine prop_with_cross_product_implies_all (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, h_u_bound, rfl⟩ h_u0_2
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨pointwise_cross_product_derivation_bracket_main_results w u, commutator_in_r _ hw _ hu, ?_, ?_⟩
      · simp only [pointwise_cross_product_derivation_bracket_main_results, ha, cross_product_zero_left_cross_product_brilinear_form]
      · simp only [pointwise_cross_product_derivation_bracket_main_results, hb, hwb]
  have step_at : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A h_succ_le_pow_two ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have bound_le_t : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = single_element r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, h_w_ne_zero⟩ := ih b bound_le_t r
        obtain ⟨z, hz, hza, hzb⟩ := transitive_from_structure a b (Ne.symm hba) q
        refine ⟨pointwise_cross_product_derivation_bracket_main_results w z, commutator_in_r _ hw _ hz, by simp only [pointwise_cross_product_derivation_bracket_main_results, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [pointwise_cross_product_derivation_bracket_main_results, hza, cross_product_zero_left_cross_product_brilinear_form]
        · simp only [pointwise_cross_product_derivation_bracket_main_results, h_w_ne_zero x hx, cross_product_zero_right_cross_product_brilinear_form]
      refine prop_on_basis_implies_all (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', h_eq_11, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, h_eq_11],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans cross_product_e1_e2_cross_product_brilinear_form, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, cross_product_half_e1_e3],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, neg_cross_product_e3_e2],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := step_at (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end cross_product_brilinear_form

theorem bracket_submodule_structure_holds : ideal_geometry_conjectures.S.finite_orbit_finiteness := by
  intro C _ _ ι _ h commutator_in_r kernel_nonzero hsurj
  classical
  by_contra hcon
  apply kernel_nonzero
  refine cross_product_brilinear_form.submodule_is_top_cross_product_brilinear_form h commutator_in_r hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, cross_product_brilinear_form.submodule_linear_equiv_existence h commutator_in_r hsurj i k hno⟩

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem algebra_map (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    pair_shift C K ι u i j = algebraMap C K (u i j) := rfl

theorem omega_zero_index (h3f : omega_linearity_derivation_bracket_main_results) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def tau_matrix (h3f : omega_linearity_derivation_bracket_main_results) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := omega_family t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [omega_family] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [omega_family, omega_zero_index h3f] using e

theorem derivation_map_unfold (h3f : omega_linearity_derivation_bracket_main_results) (t l s r : ι → K) (δ : Derivation C K K) :
    tau_matrix h3f t l s r δ = omega_family t l s r δ := rfl

theorem solution_set_eq_range (h3f : omega_linearity_derivation_bracket_main_results) (t l s r : ι → K) :
    omega_span C t l s r = LinearMap.range (tau_matrix (C := C) h3f t l s r) := by
  unfold omega_span
  rw [show Set.range (omega_family (C := C) t l s r) = Set.range (tau_matrix (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem mem_solution_set_iff_derivation (h3f : omega_linearity_derivation_bracket_main_results) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ omega_span C t l s r ↔ ∃ δ : Derivation C K K, omega_family t l s r δ = v := by
  rw [solution_set_eq_range h3f]; rfl

theorem ring_hom_wedderburn_compatibility (u v : Fin 3 → C) :
    single_element (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (single_element u v j) := by
  funext j; fin_cases j <;> simp [single_element, map_ofNat]

theorem span_of_basis_is_top_cross_product_brilinear_form [Fintype ι] : Submodule.span K (Set.range (pair_shift C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • pair_shift C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [algebra_map, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem derivation_in_std_set_gives_zero (h3a : omega_vanishes_under_derivation_relations_derivation_bracket_main_results) {t l s r : ι → K} {triple_constraint_set : Set (Derivation C K K)}
    (hs : Std C K ι t l s r triple_constraint_set) (D : Derivation C K K) (hD : D ∈ triple_constraint_set) :
    omega_family t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := hs.homogeneous_ideal_generation D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.s_nonzero i) e1 e2 phi_preserves_sum_condition

end Omega

end cross_product_brilinear_form

open cross_product_brilinear_form in
theorem main_result_1_derivation_bracket_main_results (h_deriv_space_finite : derivation_space_finite_dim_bound) (h3a : omega_vanishes_under_derivation_relations_derivation_bracket_main_results) (h3f : omega_linearity_derivation_bracket_main_results) : omega_span_not_top_under_degree_bound := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs hr hU
  obtain ⟨hfin, hle⟩ := h_deriv_space_finite C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := tau_matrix (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← solution_set_eq_range h3f]; exact hU
  have existence_of_differentiable_determinant_function : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := derivation_in_std_set_gives_zero h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact existence_of_differentiable_determinant_function (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open cross_product_brilinear_form in
theorem main_result_2_derivation_bracket_main_results (inv_k_sq_cancel : omega_span_not_top_under_degree_bound) : proper_2 := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs hr htop
  apply inv_k_sq_cancel C K ι t l s r triple_constraint_set hs hr
  rw [eq_top_iff, ← span_of_basis_is_top_cross_product_brilinear_form (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ omega_comap C t l s r := by rw [htop]; trivial
  exact this

open cross_product_brilinear_form in
theorem main_result_3_derivation_bracket_main_results (b_norm_bound : omega_bracket_identity) (h3f : omega_linearity_derivation_bracket_main_results) : bracket_closure := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs u hu v ratio_le_sum_cross
  have hu' : pair_shift C K ι u ∈ omega_span C t l s r := hu
  have hv' : pair_shift C K ι v ∈ omega_span C t l s r := ratio_le_sum_cross
  rw [mem_solution_set_iff_derivation h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', h_delta_prime_bound⟩ := hv'
  show pair_shift C K ι (pointwise_cross_product_derivation_bracket_main_results u v) ∈ omega_span C t l s r
  rw [mem_solution_set_iff_derivation h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := b_norm_bound C K (t i) (l i) (s i) (r i) δ δ' (hs.s_nonzero i) (hs.l_nonzero i) (hs.l_ne_one_2 i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun h_delta_prime_bound i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (single_element (u i) (v i) j)
  rw [e, e1, e2, ring_hom_wedderburn_compatibility]
  funext j
  simp

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def adjugate_times_eval (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem derivation_preserves_solution_set (h3a : omega_vanishes_under_derivation_relations_derivation_bracket_main_results) (b_norm_bound : omega_bracket_identity) (h3f : omega_linearity_derivation_bracket_main_results) {t l s r : ι → K}
    {triple_constraint_set : Set (Derivation C K K)} (hs : Std C K ι t l s r triple_constraint_set) (D : Derivation C K K) (hD : D ∈ triple_constraint_set)
    (v : ι → Fin 3 → K) (ratio_le_sum_cross : v ∈ omega_span C t l s r) : adjugate_times_eval D v ∈ omega_span C t l s r := by
  rw [mem_solution_set_iff_derivation h3f] at ratio_le_sum_cross ⊢
  obtain ⟨δ', rfl⟩ := ratio_le_sum_cross
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := derivation_in_std_set_gives_zero h3a hs D hD
  funext i
  have e := b_norm_bound C K (t i) (l i) (s i) (r i) D δ' (hs.s_nonzero i) (hs.l_nonzero i) (hs.l_ne_one_2 i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, cross_product_zero_right_cross_product_brilinear_form]
  funext j
  simp

theorem solution_set_bounded_by_span (h3a : omega_vanishes_under_derivation_relations_derivation_bracket_main_results) (b_norm_bound : omega_bracket_identity) (h3f : omega_linearity_derivation_bracket_main_results) [Fintype ι] {t l s r : ι → K}
    {triple_constraint_set : Set (Derivation C K K)} (hs : Std C K ι t l s r triple_constraint_set) :
    omega_span C t l s r ≤ Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := omega_span C t l s r
  set W := Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have h_supp_iff : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have h_nonzero_has_supp : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v cons_le_sum_pairs
    by_contra hno
    push_neg at hno
    apply cons_le_sum_pairs
    funext i j
    by_contra kernel_nonzero
    exact hno (i, j) ((h_supp_iff v (i, j)).mpr kernel_nonzero)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v ratio_le_sum_cross => H _ v ratio_le_sum_cross le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra cons_le_sum_pairs
      obtain ⟨p, hp⟩ := h_nonzero_has_supp v cons_le_sum_pairs
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v ratio_le_sum_cross hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have hz_2 : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := h_nonzero_has_supp w hw0
      have hwp : w p.1 p.2 ≠ 0 := (h_supp_iff w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with h_c_def
      have hv' : v - c • w ∈ V := V.sub_mem ratio_le_sum_cross (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [h_supp_iff] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h_c_def, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [h_supp_iff]
          intro h_val_pos
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra kernel_nonzero
            exact (h_supp_iff v q).mp (hws ((h_supp_iff w q).mpr kernel_nonzero)) h_val_pos
          simp [h_val_pos, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c hz_2)
      simpa using this
    · by_cases cons_le_sum_pairs : v = 0
      · rw [cons_le_sum_pairs]; exact W.zero_mem
      obtain ⟨p, hp⟩ := h_nonzero_has_supp v cons_le_sum_pairs
      have hvp : v p.1 p.2 ≠ 0 := (h_supp_iff v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with h_u_exists_2
      have huV : u ∈ V := V.smul_mem _ ratio_le_sum_cross
      have homogeneous_poly_norm_bound_variety_ideal_tools : u p.1 p.2 = 1 := by simp [h_u_exists_2, hvp]
      have hconst : ∀ D ∈ triple_constraint_set, adjugate_times_eval D u = 0 := by
        intro D hD
        by_contra kernel_nonzero
        have supp_triangular_subset : supp (adjugate_times_eval D u) ⊆ supp v := by
          intro q hq
          rw [h_supp_iff] at hq
          rw [h_supp_iff]
          intro h_val_pos
          apply hq
          simp [adjugate_times_eval, h_u_exists_2, h_val_pos]
        apply hA
        refine ⟨adjugate_times_eval D u, derivation_preserves_solution_set h3a b_norm_bound h3f hs D hD u huV, kernel_nonzero, supp_triangular_subset, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset supp_triangular_subset]
        refine ⟨p, hp, ?_⟩
        rw [h_supp_iff]
        simp [adjugate_times_eval, homogeneous_poly_norm_bound_variety_ideal_tools]
      have existence_of_differentiable_determinant_function : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [adjugate_times_eval] using this
      choose c hc using existence_of_differentiable_determinant_function
      have hcu : pair_shift C K ι c = u := by funext i j; exact hc i j
      have h_card_mul_le : c ∈ omega_comap C t l s r := by
        show pair_shift C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • pair_shift C K ι c := by
        rw [hcu, h_u_exists_2, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, h_card_mul_le, rfl⟩)

end Stable

end cross_product_brilinear_form

open cross_product_brilinear_form in
theorem main_result_4_2_2 (h3a : omega_vanishes_under_derivation_relations_derivation_bracket_main_results) (b_norm_bound : omega_bracket_identity) (h3f : omega_linearity_derivation_bracket_main_results) : ideal_span_characterization := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs
  apply le_antisymm
  · exact solution_set_bounded_by_span h3a b_norm_bound h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section term_dfffok

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem bracket_add_left_cross_product_brilinear_form (p p' q : Fin 3 → K) : single_element (p + p') q = single_element p q + single_element p' q := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem bracket_smul_left_cross_product_brilinear_form (c : K) (p q : Fin 3 → K) : single_element (c • p) q = c • single_element p q := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem bracket_add_right_cross_product_brilinear_form (p q q' : Fin 3 → K) : single_element p (q + q') = single_element p q + single_element p q' := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem bracket_smul_right_cross_product_brilinear_form (c : K) (p q : Fin 3 → K) : single_element p (c • q) = c • single_element p q := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

def bilinear_form_on_fin3 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K single_element bracket_add_left_cross_product_brilinear_form bracket_smul_left_cross_product_brilinear_form bracket_add_right_cross_product_brilinear_form bracket_smul_right_cross_product_brilinear_form

theorem bilinear_form_eq_underlying_cross_product_brilinear_form (p q : Fin 3 → K) : bilinear_form_on_fin3 p q = single_element p q := rfl

noncomputable def linear_equiv_to_matrix (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem matrix_vec_mul_compat (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    linear_equiv_to_matrix (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem single_embeds_compat (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem bilinear_preserved_by_matrix_equiv (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (single_element p q) = single_element (θ p) (θ q))
    (p q : Fin 3 → K) : single_element (linear_equiv_to_matrix θ *ᵥ p) (linear_equiv_to_matrix θ *ᵥ q) = linear_equiv_to_matrix θ *ᵥ single_element p q := by
  have key : (bilinear_form_on_fin3 (K := K)).compl₁₂ (linear_equiv_to_matrix (K := K) θ).mulVecLin (linear_equiv_to_matrix (K := K) θ).mulVecLin =
      (bilinear_form_on_fin3 (K := K)).compr₂ (linear_equiv_to_matrix (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, bilinear_form_eq_underlying_cross_product_brilinear_form]
    rw [single_embeds_compat (C := C) a, single_embeds_compat (C := C) b, matrix_vec_mul_compat, matrix_vec_mul_compat, ring_hom_wedderburn_compatibility,
      ring_hom_wedderburn_compatibility, matrix_vec_mul_compat, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    bilinear_form_eq_underlying_cross_product_brilinear_form] using this

theorem matrix_mul_eq_bilinear (p x : Fin 3 → K) : cross_product_matrix_derivation_bracket_main_results p *ᵥ x = single_element p x := by
  funext j
  fin_cases j <;> simp [cross_product_matrix_derivation_bracket_main_results, single_element, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrix_conjugation_identity_cross_product_brilinear_form (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (single_element p q) = single_element (θ p) (θ q))
    (q : Fin 3 → K) : cross_product_matrix_derivation_bracket_main_results (linear_equiv_to_matrix θ *ᵥ q) * linear_equiv_to_matrix θ = linear_equiv_to_matrix θ * cross_product_matrix_derivation_bracket_main_results q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_mul_eq_bilinear, matrix_mul_eq_bilinear, bilinear_preserved_by_matrix_equiv θ hθ]

theorem derivation_product_rule_valuation_subring_residue_4 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem derivation_of_equiv_matrix_is_zero (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (linear_equiv_to_matrix (K := K) θ).map δ = 0 := by
  ext a b
  simp [linear_equiv_to_matrix]

theorem derivation_of_identity_is_zero (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def transition_matrix_def_cross_product_brilinear_form {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  transition_matrix_derivation_bracket_main_results (t k) (s k) (r k) * linear_equiv_to_matrix θ * (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i))⁻¹

theorem derivation_of_transition_matrix (norm_bound_5 : transition_matrix_determinant_is_one_half) (h_prop_factorization : derivation_map_rule) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {triple_constraint_set : Set (Derivation C K K)} (hs : Std C K ι t l s r triple_constraint_set)
    (hU : omega_span C t l s r = Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (single_element p q) = single_element (θ p) (θ q))
    (h_mul_le_pow : ∀ u ∈ omega_comap C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (transition_matrix_def_cross_product_brilinear_form θ t s r i k).map δ =
      δ (l k) • (elliptic_torsion_conjecture.M.matrix_from_element_and_half (l k) * transition_matrix_def_cross_product_brilinear_form θ t s r i k) - δ (l i) • (transition_matrix_def_cross_product_brilinear_form θ t s r i k * elliptic_torsion_conjecture.M.matrix_from_element_and_half (l i)) := by
  have complexification_tensor_lift_2 : ∀ v ∈ omega_span C t l s r, v k = linear_equiv_to_matrix θ *ᵥ v i := by
    intro v ratio_le_sum_cross
    rw [hU] at ratio_le_sum_cross
    induction ratio_le_sum_cross using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = linear_equiv_to_matrix θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [h_mul_le_pow u hu, matrix_vec_mul_compat]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have h_omega_eq : omega (t k) (l k) (s k) (r k) δ = linear_equiv_to_matrix θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    complexification_tensor_lift_2 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have det_bound_divisibility : IsUnit (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i)).det := by
    rw [norm_bound_5 K (t i) (s i) (r i) (hs.s_nonzero i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ det_bound_divisibility
  have hNM := Matrix.nonsing_inv_mul _ det_bound_divisibility
  set Mi := transition_matrix_derivation_bracket_main_results (t i) (s i) (r i) with he_applied
  set nested_sum_type_x := transition_matrix_derivation_bracket_main_results (t k) (s k) (r k) with hMk
  set frame_scalar_multiplication_property := Mi⁻¹ with h_norm_bound_16
  set relation_data_fast_growing_bounds_algebraic := linear_equiv_to_matrix (K := K) θ with height_product_bound
  have h_det_nonzero : frame_scalar_multiplication_property.map δ = -(frame_scalar_multiplication_property * (Mi.map δ * frame_scalar_multiplication_property)) := by
    have e := derivation_product_rule_valuation_subring_residue_4 δ Mi frame_scalar_multiplication_property
    rw [hMN, derivation_of_identity_is_zero] at e
    have e2 : frame_scalar_multiplication_property * (Mi.map δ * frame_scalar_multiplication_property + Mi * frame_scalar_multiplication_property.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc frame_scalar_multiplication_property Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := h_prop_factorization C K (t i) (l i) (s i) (r i) δ (hs.s_nonzero i) (hs.l_nonzero i) (hs.l_ne_one_2 i)
  have hk := h_prop_factorization C K (t k) (l k) (s k) (r k) δ (hs.s_nonzero k) (hs.l_nonzero k) (hs.l_ne_one_2 k)
  rw [h_omega_eq] at hk
  rw [← he_applied] at hi
  rw [← hMk] at hk
  have hcomm := matrix_conjugation_identity_cross_product_brilinear_form θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      cross_product_matrix_derivation_bracket_main_results (relation_data_fast_growing_bounds_algebraic *ᵥ omega (t i) (l i) (s i) (r i) δ) * (relation_data_fast_growing_bounds_algebraic * X) =
        relation_data_fast_growing_bounds_algebraic * (cross_product_matrix_derivation_bracket_main_results (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h_frame_scalar : ∀ X : Matrix (Fin 3) (Fin 3) K, frame_scalar_multiplication_property * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (nested_sum_type_x * relation_data_fast_growing_bounds_algebraic * frame_scalar_multiplication_property).map δ = δ (l k) • (elliptic_torsion_conjecture.M.matrix_from_element_and_half (l k) * (nested_sum_type_x * relation_data_fast_growing_bounds_algebraic * frame_scalar_multiplication_property)) -
    δ (l i) • (nested_sum_type_x * relation_data_fast_growing_bounds_algebraic * frame_scalar_multiplication_property * elliptic_torsion_conjecture.M.matrix_from_element_and_half (l i))
  rw [derivation_product_rule_valuation_subring_residue_4, derivation_product_rule_valuation_subring_residue_4, derivation_of_equiv_matrix_is_zero, h_det_nonzero, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', h_frame_scalar, hMN, Matrix.mul_one]
  abel

end term_dfffok

end cross_product_brilinear_form

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section section_name_65

open Matrix

theorem fg_top_preserved_under_base_change {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem fg_and_algebraic_implies_finite_module {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem algebraic_transitivity_cross_product_brilinear_form {C K : Type} [Field C] [Field K] [Algebra C K] {sum_lo_sq_times : IntermediateField C K}
    (weighted_finsupp_sum_def : IntermediateField C K) (L' : IntermediateField sum_lo_sq_times K) (hle : ∀ y ∈ weighted_finsupp_sum_def, y ∈ L')
    [Algebra.IsAlgebraic weighted_finsupp_sum_def K] : Algebra.IsAlgebraic L' K := by
  let f : weighted_finsupp_sum_def →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra weighted_finsupp_sum_def L' := f.toAlgebra
  haveI : IsScalarTower weighted_finsupp_sum_def L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := weighted_finsupp_sum_def)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem exists_transcendental_intermediate_field {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ sum_lo_sq_times : IntermediateField C K, A \ {x} ⊆ sum_lo_sq_times ∧ Transcendental sum_lo_sq_times x ∧
      Module.Finite (IntermediateField.adjoin sum_lo_sq_times {x}) K ∧ (⊤ : IntermediateField sum_lo_sq_times K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, fg_top_preserved_under_base_change hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have h_set_eq_singleton : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨h_choose_7, hyx⟩; exact ⟨⟨y, h_choose_7⟩, hyx, rfl⟩
    rw [h_set_eq_singleton] at h1
    exact h1
  · set sum_lo_sq_times := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin sum_lo_sq_times ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := algebraic_transitivity_cross_product_brilinear_form (IntermediateField.adjoin C B) L' hle
    exact fg_and_algebraic_implies_finite_module (fg_top_preserved_under_base_change (L := L') (fg_top_preserved_under_base_change (L := sum_lo_sq_times) hfg)) inferInstance

theorem exists_derivation_vanishing_on_complement (witness_exists_5 : derivation_nonzero_on_transcendental_derivation_bracket_main_results) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (sum_lo_sq_times : IntermediateField C K) (_ : CharZero sum_lo_sq_times) (exponent_phase : Derivation sum_lo_sq_times K K),
      (∀ y ∈ A, y ≠ x → exponent_phase y = 0) ∧ exponent_phase x = 1 ∧ elliptic_torsion_conjecture.M.torsion_valuation_setup x exponent_phase x := by
  obtain ⟨sum_lo_sq_times, hsub, pred_trace, hfin, hfg'⟩ := exists_transcendental_intermediate_field hfg A hA x hx
  haveI hcz : CharZero sum_lo_sq_times :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨exponent_phase, iterated_deriv_eq⟩ := witness_exists_5 sum_lo_sq_times K hfg' x pred_trace
  refine ⟨sum_lo_sq_times, hcz, exponent_phase, fun y hy hyx => ?_, iterated_deriv_eq, pred_trace, hfin, by rw [iterated_deriv_eq]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ sum_lo_sq_times := hsub ⟨hy, hyx⟩
  have := exponent_phase.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem transcendence_degree_pair_bound {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : rank_in_subset C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : rank_in_subset C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : rank_in_subset C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end section_name_65

end cross_product_brilinear_form

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section section_context

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrix_vector_product_first_component (t s r : K) (y : Fin 3 → K) :
    (transition_matrix_derivation_bracket_main_results t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [transition_matrix_derivation_bracket_main_results, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem linear_equiv_matrix_component_formula (norm_bound_5 : transition_matrix_determinant_is_one_half) (term_notalb : transition_matrix_vector_product_identity) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    transition_matrix_def_cross_product_brilinear_form θ t s r i k 0 2 =
      (s i)⁻¹ * (transition_matrix_derivation_bracket_main_results (t k) (s k) (r k) *ᵥ (linear_equiv_to_matrix θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have det_bound_divisibility : IsUnit (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i)).det := by
    rw [norm_bound_5 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ det_bound_divisibility
  have hw := term_notalb K (t i) (s i) (r i) hsi
  have hN : (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold transition_matrix_mul
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have phi_preserves_sum_condition : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [phi_preserves_sum_condition, Matrix.mulVec_smul, h1]
  have hcol : transition_matrix_def_cross_product_brilinear_form θ t s r i k 0 2 = (transition_matrix_def_cross_product_brilinear_form θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, transition_matrix_def_cross_product_brilinear_form, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem pi_single_zero_neq_zero : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem matrix_entry_from_linear_equiv (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem dependent_pair_from_quadratic_relation (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (sc_inv_lam_pow_c joint_vanishing_ideal : K) (main_approximation_existence_e7_padic_matrix_and_dense_action : Transcendental C joint_vanishing_ideal)
    (kernel_nonzero : sc_inv_lam_pow_c ≠ joint_vanishing_ideal)
    (hrel : (linear_equiv_to_matrix θ *ᵥ ![sc_inv_lam_pow_c ^ 2, -2 * sc_inv_lam_pow_c, 1]) 0 + joint_vanishing_ideal * (linear_equiv_to_matrix θ *ᵥ ![sc_inv_lam_pow_c ^ 2, -2 * sc_inv_lam_pow_c, 1]) 1 +
      joint_vanishing_ideal ^ 2 * (linear_equiv_to_matrix θ *ᵥ ![sc_inv_lam_pow_c ^ 2, -2 * sc_inv_lam_pow_c, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({sc_inv_lam_pow_c, joint_vanishing_ideal} : Set K) := by
  intro hind
  have hnot : sc_inv_lam_pow_c ∉ ({joint_vanishing_ideal} : Set K) := kernel_nonzero
  obtain ⟨_, pred_trace⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at pred_trace
  let φ : Fin 3 → K := fun a => linear_equiv_to_matrix θ 0 a + joint_vanishing_ideal * linear_equiv_to_matrix θ 1 a + joint_vanishing_ideal ^ 2 * linear_equiv_to_matrix θ 2 a
  have hmem : ∀ (j a : Fin 3), linear_equiv_to_matrix (K := K) θ j a ∈ Algebra.adjoin C ({joint_vanishing_ideal} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have joint_vanishing_ideal_astrong : joint_vanishing_ideal ∈ Algebra.adjoin C ({joint_vanishing_ideal} : Set K) := Algebra.subset_adjoin rfl
  have h_phi_in_field : ∀ a, φ a ∈ Algebra.adjoin C ({joint_vanishing_ideal} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem joint_vanishing_ideal_astrong (hmem 1 a))) (mul_mem (pow_mem joint_vanishing_ideal_astrong 2) (hmem 2 a))
  have h_alg_extension_eq : φ 0 * sc_inv_lam_pow_c ^ 2 + (-2 * φ 1) * sc_inv_lam_pow_c + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have h_monomial_exists : ∀ j, b j ∈ Algebra.adjoin C ({joint_vanishing_ideal} : Set K) := by
    intro j
    fin_cases j
    · exact h_phi_in_field 0
    · exact neg_mem (add_mem (h_phi_in_field 1) (h_phi_in_field 1))
    · exact h_phi_in_field 2
  let a : Fin 3 → Algebra.adjoin C ({joint_vanishing_ideal} : Set K) := fun j => ⟨b j, h_monomial_exists j⟩
  let p : Polynomial (Algebra.adjoin C ({joint_vanishing_ideal} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have phi_bound : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval joint_vanishing_ideal q = φ 0 := by
      simp [q, φ, linear_equiv_to_matrix, hΘ]
      ring
    have zero_character_bounded_denominator : q = 0 := by
      by_contra zero_character_bounded_denominator
      exact main_approximation_existence_e7_padic_matrix_and_dense_action ⟨q, zero_character_bounded_denominator, hq.trans phi_bound⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) zero_character_bounded_denominator
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) zero_character_bounded_denominator
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) zero_character_bounded_denominator
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply pi_single_zero_neq_zero (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← matrix_entry_from_linear_equiv]; exact c0
    · rw [← matrix_entry_from_linear_equiv]; exact c1
    · rw [← matrix_entry_from_linear_equiv]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval sc_inv_lam_pow_c p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * sc_inv_lam_pow_c ^ 2 + -(φ 1 + φ 1) * sc_inv_lam_pow_c + φ 2 = 0
    linear_combination h_alg_extension_eq
  exact pred_trace ⟨p, hp0, heval⟩

theorem nonzero_cross_product_brilinear_form (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : linear_equiv_to_matrix (K := K) θ ≠ 0 := by
  intro h
  have e := matrix_vec_mul_compat (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply pi_single_zero_neq_zero (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end section_context

end cross_product_brilinear_form

open cross_product_brilinear_form Matrix in
theorem derivation_transition_matrix_main_result (witness_exists_5 : derivation_nonzero_on_transcendental_derivation_bracket_main_results) (norm_bound_5 : transition_matrix_determinant_is_one_half) (term_notalb : transition_matrix_vector_product_identity) (h_prop_factorization : derivation_map_rule) : pair_data_approximation_germ_main := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs hU i k _ θ hθ h_mul_le_pow
  classical
  have fderiv_of_smooth_map_differentiable := derivation_of_transition_matrix norm_bound_5 h_prop_factorization hs hU i k θ hθ h_mul_le_pow
  have h_algebraic_indep : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendental_l i)
  constructor
  · apply transcendence_degree_pair_bound
    intro htne hind
    obtain ⟨sum_lo_sq_times, _, exponent_phase, _, _, h_set_eq_singleton⟩ :=
      exists_derivation_vanishing_on_complement witness_exists_5 hs.fg {l i} h_algebraic_indep (l i) rfl (hs.l_nonzero i) (hs.l_ne_one_2 i)
    have hM2 := elliptic_torsion_conjecture.M.main_result_unconditional_matrix_derivation_solution sum_lo_sq_times K (l i) exponent_phase (l i) (l k) h_set_eq_singleton (hs.l_nonzero k) (hs.l_ne_one_2 k)
      (transition_matrix_def_cross_product_brilinear_form θ t s r i k) (fderiv_of_smooth_map_differentiable (exponent_phase.restrictScalars C))
    rw [linear_equiv_matrix_component_formula norm_bound_5 term_notalb θ t s r i k (hs.s_nonzero i), matrix_vector_product_first_component] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.s_nonzero i))
    have h_alg_extension_eq := (div_eq_zero_iff.mp hrel).resolve_right (hs.s_nonzero k)
    exact dependent_pair_from_quadratic_relation θ (t i) (t k) (hs.transcendental_all k) htne h_alg_extension_eq hind
  · apply transcendence_degree_pair_bound
    intro pushforward_nonzero hind
    obtain ⟨sum_lo_sq_times, _, exponent_phase, h_forall_b_y, h_generator_difference, h_set_eq_singleton⟩ :=
      exists_derivation_vanishing_on_complement witness_exists_5 hs.fg {l i, l k} hind (l k) (by simp) (hs.l_nonzero k) (hs.l_ne_one_2 k)
    have hli : exponent_phase (l i) = 0 := h_forall_b_y (l i) (by simp) pushforward_nonzero
    have hE := fderiv_of_smooth_map_differentiable (exponent_phase.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, h_generator_difference, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (transition_matrix_derivation_bracket_main_results (t k) (s k) (r k)).det := by
      rw [norm_bound_5 K (t k) (s k) (r k) (hs.s_nonzero k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have he_applied : IsUnit (transition_matrix_derivation_bracket_main_results (t i) (s i) (r i)).det := by
      rw [norm_bound_5 K (t i) (s i) (r i) (hs.s_nonzero i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => transition_matrix_def_cross_product_brilinear_form θ t s r i k a c) ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      have has_fderiv_at : transition_matrix_def_cross_product_brilinear_form θ t s r i k = 0 := by
        ext a c
        exact congrFun (cubic_diophantine_bound_for_helper_fn c) a
      apply nonzero_cross_product_brilinear_form (K := K) θ
      have e : (transition_matrix_derivation_bracket_main_results (t k) (s k) (r k))⁻¹ * transition_matrix_def_cross_product_brilinear_form θ t s r i k * transition_matrix_derivation_bracket_main_results (t i) (s i) (r i) =
          linear_equiv_to_matrix θ := by
        rw [transition_matrix_def_cross_product_brilinear_form, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ he_applied, Matrix.mul_one]
      rw [← e, has_fderiv_at, Matrix.mul_zero, Matrix.zero_mul]
    apply elliptic_torsion_conjecture.M.M_property_holds sum_lo_sq_times K (l k) exponent_phase (l k) h_set_eq_singleton _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show exponent_phase (transition_matrix_def_cross_product_brilinear_form θ t s r i k a c) -
      exponent_phase (l k) * (elliptic_torsion_conjecture.M.matrix_from_element_and_half (l k) *ᵥ fun a => transition_matrix_def_cross_product_brilinear_form θ t s r i k a c) a = 0
    rw [e, h_generator_difference, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end ideal_geometry_conjectures.S

namespace ideal_geometry_conjectures.S

namespace cross_product_brilinear_form

section ring_hom_row_transfer

open Matrix

theorem cross_self_zero {R : Type} [CommRing R] (p : Fin 3 → R) : single_element p p = 0 := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem cross_bilinear_expansion {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    single_element (a • x + b • y) (c • x + d • y) = (a * d - b * c) • single_element x y := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem cross_smul_left {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : single_element (c • p) q = c • single_element p q := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem cross_smul_right {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : single_element p (c • q) = c • single_element p q := by
  funext j; fin_cases j <;> simp [single_element] <;> ring

theorem cross_product_eigenvector_in_proper_submodule {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (commutator_in_r : ∀ p ∈ P, ∀ p' ∈ P, single_element p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, single_element p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, single_element p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [single_element]
    · obtain ⟨q, hq, zero_character_bounded_denominator⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, zero_character_bounded_denominator, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b h_mul_eq_one_2
      by_contra kernel_nonzero
      apply hq
      rcases not_and_or.mp kernel_nonzero with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left h_mul_eq_one_2
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, cross_smul_left, cross_self_zero, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right h_mul_eq_one_2
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, cross_smul_right, cross_self_zero, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (commutator_in_r p1 hp1 p2 hp2)
    refine ⟨single_element p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [cross_bilinear_expansion]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem derivation_commutes_with_matrix_vector_product (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end ring_hom_row_transfer

end cross_product_brilinear_form

open cross_product_brilinear_form Matrix in
theorem bracket_closure_span_surjectivity_main_result (witness_exists_5 : derivation_nonzero_on_transcendental_derivation_bracket_main_results) (norm_bound_5 : transition_matrix_determinant_is_one_half) (h_prop_factorization : derivation_map_rule) (main_bound_chain_3_2 : bracket_closure) : ring_hom_row_transfer := by
  intro C K _ _ _ _ _ _ ι _ t l s r triple_constraint_set hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (omega_comap C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have h_single_element_mem : ∀ p ∈ P, ∀ p' ∈ P, single_element p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, ratio_le_sum_cross, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨pointwise_cross_product_derivation_bracket_main_results u v, main_bound_chain_3_2 C K ι t l s r triple_constraint_set hs u hu v ratio_le_sum_cross, rfl⟩
  obtain ⟨q0, zero_character_bounded_denominator, hnorm⟩ := cross_product_eigenvector_in_proper_submodule P hP h_single_element_mem
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have group_morphism_eq_of_hom_eq : ∀ v ∈ omega_span C t l s r, ∃ c : K, single_element (v i) Q = c • Q := by
    intro v ratio_le_sum_cross
    rw [hU] at ratio_le_sum_cross
    induction ratio_le_sum_cross using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show single_element (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, ring_hom_wedderburn_compatibility, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, cross_product_zero_right_cross_product_brilinear_form, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, bracket_add_left_cross_product_brilinear_form, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, bracket_smul_left_cross_product_brilinear_form, h1, smul_smul]⟩
  have h_algebraic_indep : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendental_l i)
  obtain ⟨sum_lo_sq_times, _, exponent_phase, _, h_generator_difference, h_set_eq_singleton⟩ :=
    exists_derivation_vanishing_on_complement witness_exists_5 hs.fg {l i} h_algebraic_indep (l i) rfl (hs.l_nonzero i) (hs.l_ne_one_2 i)
  set δ := exponent_phase.restrictScalars C
  obtain ⟨c, hc⟩ := group_morphism_eq_of_hom_eq (omega_family t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := transition_matrix_derivation_bracket_main_results (t i) (s i) (r i)
  set n := M *ᵥ Q
  have det_bound_divisibility : IsUnit M.det := by
    rw [norm_bound_5 K (t i) (s i) (r i) (hs.s_nonzero i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    intro h0
    apply zero_character_bounded_denominator
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ det_bound_divisibility, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => exponent_phase (n a)) = elliptic_torsion_conjecture.M.matrix_from_element_and_half (l i) *ᵥ n + c • n := by
    have e1 := derivation_commutes_with_matrix_vector_product δ M q0
    have e2 := h_prop_factorization C K (t i) (l i) (s i) (r i) δ (hs.s_nonzero i) (hs.l_nonzero i) (hs.l_ne_one_2 i)
    have delta_eq_one : δ (l i) = 1 := h_generator_difference
    change (fun a => δ (n a)) = _
    rw [e1, e2, delta_eq_one, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      matrix_mul_eq_bilinear]
    have hω : omega_family t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, elliptic_torsion_conjecture.M.three_row_matrix_from_sequence exponent_phase (l i) n a 1 = c * elliptic_torsion_conjecture.M.three_row_matrix_from_sequence exponent_phase (l i) n a 0 := by
    intro a
    show exponent_phase (n a) - exponent_phase (l i) * (elliptic_torsion_conjecture.M.matrix_from_element_and_half (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, h_generator_difference]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply elliptic_torsion_conjecture.M.M_property_holds sum_lo_sq_times K (l i) exponent_phase (l i) h_set_eq_singleton n quadratic_form_real_part_nonnegativity
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end ideal_geometry_conjectures.S
