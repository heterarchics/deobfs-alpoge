import Proofs.matrix_exp_structural_axioms

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace almost_complex_lattice_automorphic.N.rational_embedding_complement
open Filter Topology
variable {n : ℕ}

def int_to_real_matrix_map (z : vec_2 n ℤ) : vec_2 n ℝ := int_to_rat_coe (cast_vec_int_to_rat z)
theorem toR_mem_span_toR {U : nat_le_mul_class n} {x : vec_2 n ℚ} (h : x ∈ U) : int_to_rat_coe x ∈ real_span_lie U := Submodule.subset_span ⟨x, h, rfl⟩
theorem real_span_le_iff {U U' : nat_le_mul_class n} (h : U ≤ U') : real_span_lie U ≤ real_span_lie U' := Submodule.span_mono (Set.image_mono h)
theorem coe_add_2 (x y : vec_2 n ℚ) : int_to_rat_coe (x + y) = int_to_rat_coe x + int_to_rat_coe y := funext fun _ => Rat.cast_add _ _
theorem scalar_smul_map_commutes (t : ℚ) (x : vec_2 n ℚ) : int_to_rat_coe (t • x) = (t : ℝ) • int_to_rat_coe x := funext fun _ => Rat.cast_mul _ _

theorem exp_ad_in_closure {U : nat_le_mul_class n} {x : vec_2 n ℝ} (h : x ∈ real_span_lie U) {O : Set (vec_2 n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, cast_vec_int_to_rat z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • int_to_real_matrix_map z ∈ O := by
  have : x ∈ closure (int_to_rat_coe '' (U : Set (vec_2 n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, coe_add_2 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, scalar_smul_map_commutes p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : cast_vec_int_to_rat (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, cast_vec_int_to_rat]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [int_to_real_matrix_map, e, scalar_smul_map_commutes, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem map_complement {W : Submodule ℝ (vec_2 n ℝ)} {z u : vec_2 n ℝ} {φ : vec_2 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem separating_functional {W : Submodule ℝ (vec_2 n ℝ)} {x : vec_2 n ℝ} (h : x ∉ W) : ∃ φ : vec_2 n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem Z_satisfies_relation (S x : vec_2 n ℝ) {O : Set (vec_2 n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem positive_half_space_open (φ : vec_2 n ℝ →ₗ[ℝ] ℝ) {x : vec_2 n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure cartan_matrix_condition {ι : Type} [Fintype ι] (W W' : Submodule ℝ (vec_2 n ℝ)) (N : ι → vec_2 n ℤ) (c : ι → vec_2 n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (int_to_real_matrix_map (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (int_to_real_matrix_map (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • int_to_real_matrix_map (N j) ∈ W
def probability_x {ι : Type} [Fintype ι] (N : ι → vec_2 n ℤ) (c : ι → vec_2 n ℝ →ₗ[ℝ] ℝ) : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (int_to_real_matrix_map (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (vec_2 n ℝ)} {N : ι → vec_2 n ℤ} {c : ι → vec_2 n ℝ →ₗ[ℝ] ℝ}
theorem coprod_map_apply_eq_sum_elim (v : vec_2 n ℝ) : probability_x N c v = v - ∑ j, c j v • int_to_real_matrix_map (N j) := by simp [probability_x, LinearMap.sum_apply]
theorem cartan_matrix_condition.span_implies (h : cartan_matrix_condition W₁ W' N c) {v} (boolean_component_weight : v ∈ W₁) : probability_x N c v = v := by simp [coprod_map_apply_eq_sum_elim, h.low _ v boolean_component_weight]
theorem cartan_matrix_condition.min_add_x {N₀ : κ → vec_2 n ℤ} {c₀ : κ → vec_2 n ℝ →ₗ[ℝ] ℝ} (h₀ : cartan_matrix_condition W W₁ N₀ c₀) (h : cartan_matrix_condition W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, int_to_real_matrix_map (N₀ j) ∈ W₁) : cartan_matrix_condition W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ probability_x N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.span_implies (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.span_implies (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, coprod_map_apply_eq_sum_elim, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v boolean_component_weight => (congrArg (c₀ j) (h.span_implies (le boolean_component_weight))).trans (h₀.low j v boolean_component_weight), fun j v boolean_component_weight => h.low j v (le boolean_component_weight)⟩
  rem v boolean_component_weight := by
    have := h₀.rem _ (h.rem v boolean_component_weight)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, coprod_map_apply_eq_sum_elim] using this
theorem make_val_from_sign_int {z : vec_2 n ℤ} {x : vec_2 n ℝ} {φ : vec_2 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (int_to_real_matrix_map z) ≠ 0) (x0 : φ x ≠ 0)
    (m : int_to_real_matrix_map z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : cartan_matrix_condition W W' (fun _ : Unit => z) fun _ => (φ (int_to_real_matrix_map z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v boolean_component_weight := mul_eq_zero_of_right _ (h v boolean_component_weight)
  rem v boolean_component_weight := map_complement h x0 (le (sub_mem boolean_component_weight (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem approximate_function (V' : nat_le_mul_class n) (V : nat_le_mul_class n) : V ≤ V' → ∀ S ∈ real_span_lie V', S ∉ real_span_lie V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → vec_2 n ℤ) (c : _), cartan_matrix_condition (real_span_lie V) (real_span_lie V') N c ∧ ∀ j, cast_vec_int_to_rat (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • int_to_real_matrix_map (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : vec_2 n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : real_span_lie V' ≤ real_span_lie V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := separating_functional s2
    obtain ⟨z, integer_matrix_one, s, s0, total_scale, power_p_minus_one_in_closure⟩ := exp_ad_in_closure s1 (inter_mem o (positive_half_space_open φ (a ▸ one_pos)))
    have := sg φ s0 power_p_minus_one_in_closure
    exact ⟨Unit, _, _, _, make_val_from_sign_int b this.ne' (a ▸ one_ne_zero) (toR_mem_span_toR integer_matrix_one) h, fun _ =>
      ⟨integer_matrix_one, ⟨s, s0, total_scale⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := separating_functional c0_prime_bound
  have bound_iterated : ∀ w ∈ real_span_lie V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have k_leq_R_bound : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, main_composite_vanishing_transfer⟩ := Z_satisfies_relation S x o
  obtain ⟨z, integer_matrix_one, s, s0, total_scale, power_p_minus_one_in_closure⟩ := exp_ad_in_closure (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem main_composite_vanishing_transfer (positive_half_space_open φ (by
    rwa [map_add, k_leq_R_bound, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 power_p_minus_one_in_closure
  obtain ⟨ε, ε0, h_lattice_approximation⟩ := Z_satisfies_relation S (-int_to_real_matrix_map z) o
  have m0 : cast_vec_int_to_rat z ∈ V ⊔ Submodule.span ℚ {cast_vec_int_to_rat z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : int_to_real_matrix_map z ∈ real_span_lie (V ⊔ Submodule.span ℚ {cast_vec_int_to_rat z}) := toR_mem_span_toR m0
  have up : real_span_lie (V ⊔ Submodule.span ℚ {cast_vec_int_to_rat z}) ≤ real_span_lie V ⊔ Submodule.span ℝ {int_to_real_matrix_map z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [coe_add_2, scalar_smul_map_commutes]
    exact Submodule.add_mem_sup (toR_mem_span_toR hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have cancellation_mod_three : S ∉ real_span_lie (V ⊔ Submodule.span ℚ {cast_vec_int_to_rat z}) := fun y => s2 (map_complement bound_iterated p.ne' (up y) k_leq_R_bound)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (bound_iterated _ (toR_mem_span_toR (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 integer_matrix_one)) (S + ε • -int_to_real_matrix_map z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (toR_mem_span_toR integer_matrix_one))))
    (fun y => cancellation_mod_three ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem h_lattice_approximation (positive_half_space_open (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, k_leq_R_bound, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (make_val_from_sign_int bound_iterated p.ne' p.ne' m up).min_add_x B (real_span_le_iff le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨integer_matrix_one, ⟨s, s0, total_scale⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [coprod_map_apply_eq_sum_elim, map_sub, k_leq_R_bound, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => cancellation_mod_three ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem span_membership_set : image_density_property := by
  intro n r V S O monomial_to_poly v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → vec_2 n ℤ) (k : ι → ℕ) (c : _), cartan_matrix_condition ⊥ (real_span_lie (V r)) N c ∧
      ∀ j, k j < r ∧ cast_vec_int_to_rat (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • int_to_real_matrix_map (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ real_span_lie (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v boolean_component_weight => (sub_eq_zero.1 (B.rem v boolean_component_weight)).trans (e.sum_comp fun j => c j v • int_to_real_matrix_map (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • int_to_real_matrix_map (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v boolean_component_weight => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ boolean_component_weight
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := approximate_function _ _ (monomial_to_poly r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.min_add_x B' bot_le fun j => toR_mem_span_toR (monomial_to_poly (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := H j
    exact ⟨bound_iterated.trans r.lt_succ_self, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly.trans_eq (congrArg (c j) (B'.span_implies (real_span_le_iff (monomial_to_poly bound_iterated) (h _ (by omega)).1))).symm,
      fun v boolean_component_weight => (congrArg (c j) (B'.span_implies (real_span_le_iff (monomial_to_poly bound_iterated.le) boolean_component_weight))).trans (le_two_pow_T v boolean_component_weight)⟩

end almost_complex_lattice_automorphic.N.rational_embedding_complement
