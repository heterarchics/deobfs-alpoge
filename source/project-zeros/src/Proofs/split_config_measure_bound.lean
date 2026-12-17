module

public import Proofs.adherence_kernel_valuation
public import Proofs.delta_family_embedding

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def split_permutation_action_on_configurations (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : evaluation_continuity_factorization (I ∪ I') j) : evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j :=
  ((g c).1 • ω.lift_to_power subset_union_left, (g c).2 • ω.lift_to_power subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_action_is_injective (c : Fin m) :
    Function.Injective (split_permutation_action_on_configurations g c : evaluation_continuity_factorization (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [split_permutation_action_on_configurations, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact evaluation_continuity_factorization.split_map_injective subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem perm_action_eval_equiv (σ : Equiv.Perm (Fin (2 ^ j))) (Y : tree_node_tree_pullback_submodule Nat_index_type) (ω ω' : evaluation_continuity_factorization I j) :
    (σ • ω).approximation_step_frobenius_approximation_convergence Y = (σ • ω').approximation_step_frobenius_approximation_convergence Y ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y := by
  rw [evaluation_continuity_factorization.perm_smul_eval, evaluation_continuity_factorization.perm_smul_eval]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem combined_configuration_evaluation_decomposition (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : evaluation_continuity_factorization (I ∪ I') j) : ω.approximation_step_frobenius_approximation_convergence (x.add x' e) = ω'.approximation_step_frobenius_approximation_convergence (x.add x' e) ↔
      (split_permutation_action_on_configurations g c ω).1.approximation_step_frobenius_approximation_convergence (x e) = (split_permutation_action_on_configurations g c ω').1.approximation_step_frobenius_approximation_convergence (x e) ∧
      (split_permutation_action_on_configurations g c ω).2.approximation_step_frobenius_approximation_convergence (x' e) = (split_permutation_action_on_configurations g c ω').2.approximation_step_frobenius_approximation_convergence (x' e) := by
  rw [add_eval_equals_pointwise_inf he,
    evaluation_continuity_factorization.eval_inf_decomposition_indexed_norm_entropy_fiber_3 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [split_permutation_action_on_configurations, perm_action_eval_equiv]

def energy_vector (E : Finset ℝ) (j : ℕ) (e : E) : euclidean_plane := !₂[e * log_ratio_expr j, 0]

structure parameter_constraints_modular_lift_approximations (I I' : Finset Nat_index_type) (E : Finset ℝ) (x x' : path_x Nat_index_type) : Prop where
  on : is_valid_indexed_element I x
  h_valid_index : is_valid_indexed_element I' x'
  sub : common_energy_set_of_element x ⊆ E
  sub' : common_energy_set_of_element x' ⊆ E
  sub_add : common_energy_set_of_element (x.add x') ⊆ E

private theorem measure_bound (hx : x.is_admissible_path_admissible_path_inner_product) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    corner_distance_structure (R * log_ratio_expr j) (extended_state_with_energy_construction I j x E) (canonical_energy_state I j x) :=
  exists_approximation_with_bound_indexed_norm_entropy_fiber hx (x_has_min_set hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (positivity_entropy_determinant_bounds j).le

private theorem configuration_measure_bound (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (extended_state_with_energy_construction I j x E).max_distance ≤ R * log_ratio_expr j :=
  norm_bound_by_radius_times_scale hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem product_configuration_measure_bound (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((extended_state_with_energy_construction I j x E).mul (extended_state_with_energy_construction I' j x' E)).max_distance ≤ R * log_ratio_expr j := by
  rw [weighted_family.mul_weight_eq_max]
  exact max_le (configuration_measure_bound hR hE) (configuration_measure_bound hR hE)

private theorem entropy_approximation_forward (h : parameter_constraints_modular_lift_approximations I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j) × Fin n → evaluation_continuity_factorization (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, split_permutation_action_on_configurations g (φ β).2 (φ β).1 = β.1)
    (hδ : |weighted_integral (x.add x') (I ∪ I') j - (weighted_integral x I j + weighted_integral x' I' j)| ≤ δ) (c : ℝ) :
    bounded_approximate_embedding φ (Fin m) (energy_vector E j) δ (R * log_ratio_expr j) (((canonical_energy_state I j x).mul (canonical_energy_state I' j x')).up c)
      ((canonical_energy_state (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (weighted_family.structure_dominance_transitive_closure.mul (approx_construction_monotone_in_set h.sub) (approx_construction_monotone_in_set h.sub')).up le_rfl,
    approximate_embedding_main hφ (fun β => (φ β).2) _ (((option_rec ..).mul (option_rec ..)).up c)
      ((option_rec ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (measure_bound ⟨_, (is_valid_indexed_element.add h.on h.h_valid_index).2⟩ hE).up c, product_configuration_measure_bound hR hE,
    configuration_measure_bound (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (combined_configuration_evaluation_decomposition (g := g) h.on h.h_valid_index (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [weighted_family.up, weighted_family.mul, extended_state_with_energy_construction]; linarith [(abs_le.1 hδ).2]

private theorem entropy_approximation_reverse (h : parameter_constraints_modular_lift_approximations I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : evaluation_continuity_factorization (I ∪ I') j × Fin m → (evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = split_permutation_action_on_configurations g β.2 β.1)
    (hδ : |weighted_integral (x.add x') (I ∪ I') j - (weighted_integral x I j + weighted_integral x' I' j)| ≤ δ) (c : ℝ) :
    bounded_approximate_embedding φ (Fin m) (energy_vector E j) δ (R * log_ratio_expr j) ((canonical_energy_state (I ∪ I') j (x.add x')).up c)
      (((canonical_energy_state I j x).mul (canonical_energy_state I' j x')).up c) := by
  refine ⟨_, _, (approx_construction_monotone_in_set h.sub_add).up le_rfl,
    approximate_embedding_main hφ (fun β => β.2) _ ((option_rec ..).up c)
      (((option_rec ..).mul (option_rec ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((measure_bound ⟨_, h.on.2⟩ hE).mul (measure_bound ⟨_, h.h_valid_index.2⟩ hE)).up c,
    configuration_measure_bound (I := I ∪ I') (x := x.add x') hR hE, product_configuration_measure_bound hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.approximation_step_frobenius_approximation_convergence (x e) = (φ β').1.1.approximation_step_frobenius_approximation_convergence (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.approximation_step_frobenius_approximation_convergence (x' e) = (φ β').1.2.approximation_step_frobenius_approximation_convergence (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (combined_configuration_evaluation_decomposition (g := g) h.on h.h_valid_index (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [weighted_family.up, weighted_family.mul, extended_state_with_energy_construction]; linarith [(abs_le.1 hδ).1]

private theorem entropy_additivity_bound (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → path_x Nat_index_type × path_x Nat_index_type) (hz : ∀ i, is_valid_indexed_element I (z i).1 ∧ is_valid_indexed_element I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, parameter_constraints_modular_lift_approximations I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |weighted_integral ((z i).1.add (z i).2) (I ∪ I') j - (weighted_integral (z i).1 I j + weighted_integral (z i).2 I' j)| ≤
          C * (log_ratio_expr j * (j + 1)) := by
  classical
  choose C hC using fun i => seminorm_add_error_bound hd (hz i).1 (hz i).2
  let B i := common_energy_set_of_element (z i).1 ∪ common_energy_set_of_element (z i).2 ∪ common_energy_set_of_element ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (positivity_entropy_determinant_bounds j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact kernel_elements_positive he

private theorem log_inequality_basic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_kZ {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem asymptotic_log_power_bounds {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (log_ratio_expr j * (j + 1))) +
      2 * Real.pi * (R * log_ratio_expr j) * (C' * (j + 1)) + 14 * (R * log_ratio_expr j) * L) ≤ η := by
  have hw := times_succ_tends_zero
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (log_ratio_expr j * (j + 1))) +
      2 * Real.pi * R * C' * (log_ratio_expr j * (j + 1)) + 14 * R * L * log_ratio_expr j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tends_zero.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem eventually_matrix_bound (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    entropy_additivity_bound hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := balanced_group_action_existence subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [asymptotic_log_power_bounds hη hhi C R C₂ L, asymptotic_log_power_bounds hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j h_intro_57 hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, h_lo_nonneg_2, hm, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hch, hS⟩ := hC₂ j hj
  have radical_mem : #(I ∪ I') ≤ j := by omega
  have := evaluation_continuity_factorization.omega_S_nonempty ((card_le_card (subset_union_left (s₂ := I'))).trans radical_mem)
  have := evaluation_continuity_factorization.omega_S_nonempty ((card_le_card (subset_union_right (s₁ := I))).trans radical_mem)
  have := evaluation_continuity_factorization.omega_S_nonempty radical_mem
  let S : evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j → Finset (Fin m') := fun y => {c | ∃ ω, split_permutation_action_on_configurations g c ω = y}
  have local_smoothness : ∀ y c, c ∈ S y ↔ ∃ ω, split_permutation_action_on_configurations g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j) := inferInstance
  have hm0 : 0 < m' := h_lo_nonneg_2.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * log_ratio_expr j := mul_nonneg hR (positivity_entropy_determinant_bounds j).le
  have hq : ∀ p, ‖energy_vector E j p‖ ≤ R * log_ratio_expr j := fun p => by
    rw [energy_vector, norm_of_two_element_vector, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (positivity_entropy_determinant_bounds j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (positivity_entropy_determinant_bounds j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_le_kZ hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := injective_factorization_from_upper_fiber_bound (split_permutation_action_on_configurations g) split_action_is_injective S local_smoothness fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, h_lo_nonneg_2.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (matrix_extremal_bound_via_bounded_embedding F hφ hR' hq
      (fun k => entropy_approximation_reverse (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j radical_mem) (-(b k).h))
      (fun i => entropy_approximation_reverse (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j radical_mem) (a i).h) m
      (log_inequality_basic (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right h_intro_57 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := injective_factorization_from_lower_fiber_bound (split_permutation_action_on_configurations g) S local_smoothness fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, h_lo_nonneg_2⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (matrix_extremal_bound_via_bounded_embedding F hφ hR' hq
      (fun k => entropy_approximation_forward (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j radical_mem) (-(b k).h))
      (fun i => entropy_approximation_forward (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j radical_mem) (a i).h) m
      (log_inequality_basic (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ⊢; linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
