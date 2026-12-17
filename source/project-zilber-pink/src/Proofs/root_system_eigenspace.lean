import Proofs.filtered_submodule_filtration

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem cartan_involution_structure.theta_negation_on_basis (C : cartan_involution_structure κ θ) (i : Fin r) : θ (h_lift_zmod e (θ ∘ e) i) = -h_lift_zmod e (θ ∘ e) i := by
  rw [h_lift_zmod, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.apply_group_element_at_index (C : cartan_involution_structure κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅h_lift_zmod e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : period_domain_seminorm_axiom_bundle e (θ ∘ e) :=
  ⟨O.exp_decay_factor, fun i j => (C.lie _ _).symm.trans (by rw [O.exp_decay_factor, map_zero]), O.eval_shifted, O.he,
    fun i => C.bracket_theta_eigenvalue_negation (C.theta_negation_on_basis i) (O.he i), fun i => C.ad_double_root_element (C.theta_negation_on_basis i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.bracket_with_basis_element (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅period_domain_seminorm_axiom_bundle.shifted_set e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using period_domain_seminorm_axiom_bundle.bracket_partial_sum_eigenvalue (fun i => O.weight_at_j_nonzero i j) s

theorem Or.three_way_shifted_sum (P : complex_structure_data κ θ y p) (O : Or θ y e) (F : period_domain_seminorm_axiom_bundle e (θ ∘ e)) (s : Finset (Fin r)) :
    principal_element_conditions θ y (∑ i ∈ s, e i) (period_domain_seminorm_axiom_bundle.shifted_set e (θ ∘ e) s) := by
  have n : θ (period_domain_seminorm_axiom_bundle.shifted_set e (θ ∘ e) s) = -period_domain_seminorm_axiom_bundle.shifted_set e (θ ∘ e) s := by simp [period_domain_seminorm_axiom_bundle.shifted_set, P.theta_negation_on_basis]
  refine ⟨by simpa [-map_sum, period_domain_seminorm_axiom_bundle.shifted_set] using (O.row_update_pair s 1 1).symm, ?_, ?_, fun c x h k => F.tower_one_lower_bound h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.bracket_with_basis_element, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, period_domain_seminorm_axiom_bundle.bracket_partial_sum_eigenvalue (m := 0) (by simpa [-lie_sub] using O.h_nonzero P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.bracket_theta_eigenvalue_negation n (O.bracket_with_basis_element s j), O.bracket_with_basis_element, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem principal_element_conditions.uniform_ball {E w : G} (P : complex_structure_data κ θ y p) (T : principal_element_conditions θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  loc_nonvanishing_eventually (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.ad_double_root_element (T.neg_2 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.tower_one_lower_bound _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.tower_one_lower_bound m x k h))).1])))
      (bracket_eigenvalue_sum (J_mem_ev_J.1 ha) (bracket_eigenvalue_sum (J_mem_ev_J.1 hb) (bracket_eigenvalue_sum (J_mem_ev_J.1 hc) h)))) mem_top

theorem period_domain_seminorm_axiom_bundle.step_2a5_reduction {f : Fin r → G} (F : period_domain_seminorm_axiom_bundle e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅period_domain_seminorm_axiom_bundle.shifted_set e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.lift_equiv (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, existence_bound_nat_param, -⟩
    · simp [z]
    · rw [existence_bound_nat_param]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (period_domain_seminorm_axiom_bundle.bracket_partial_sum_eigenvalue b s)

theorem weight_decomposition_membership_filtration_weight_decomposition (C : cartan_involution_structure κ θ) (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ to_onnf_abbrev W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : ad_invariant_submodule_filtration_weight_decomposition H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := exists_lie_algebra_embedding C F D
  refine fun _ m => loc_nonvanishing_eventually (P := (W b).comap (ad H)) (F.ad_double_root_element a2) (F.star_preserves_lie_bracket (F.w_is_grade_zero a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.degree_2 a2 n k
  exact (congrArg (· ∈ W b) (h c x (eigenvector_in_graded_component C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem Iwasawa_decomposition (P : complex_structure_data κ θ y p) (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (quotient_top_decomposition P.tocartan_involution_structure F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.exists_commute _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : cartan_involution_structure κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, cartan_involution_structure κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ quasi_parallelogram_law κ θ (q x) (q x) ≤ quasi_parallelogram_law κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have image_in_domain : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.q_vanishes_beyond_n (by rw [cartan_involution_structure.twisted_bilinear_form_eval, ← C.iso, (image_in_domain x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (image_in_domain _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [cartan_involution_structure.twisted_bilinear_form_eval, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, pm_identity x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, q_bracket_bound t a, pm_identity s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (image_in_domain (θ t)).2 fun u m => by rw [← C.iso]; exact (image_in_domain t).1 a _ (st u m)
    have o : quasi_parallelogram_law κ θ s t = 0 := neg_eq_zero.2 ((image_in_domain _).1 a' s b)
    simp [q_bracket_bound t a, pm_identity s b, q_bracket_bound _ a', pm_identity _ (st s b), C.twisted_form_symmetric t s, o, C.twisted_form_nonneg]

theorem graded_component_vanishes_under_commutation (C : cartan_involution_structure κ θ) (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (q_bracket_bound : ∀ x, q (θ x) = θ (q x))
    (pm_identity : ∀ b, ∀ x ∈ W b, q x ∈ W b) (ev_negation_identity : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (boolean_component_weight : ∀ i, v i ∈ to_onnf_abbrev W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ to_onnf_abbrev W θ (b i) := fun i => ⟨pm_identity _ _ (boolean_component_weight i).1, mem_comap.2 (q_bracket_bound _ ▸ pm_identity _ _ (boolean_component_weight i).2)⟩
  have k := pairing_vanishes_across_degrees C F D (g i) (c := 0) ⟨ev_negation_identity, mem_comap.2 (by rwa [← q_bracket_bound, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => pairing_vanishes_across_degrees C F D (g i) (g j) (u j a c)] at k
  exact C.q_vanishes_beyond_n k

end almost_complex_lattice_automorphic.N.A
