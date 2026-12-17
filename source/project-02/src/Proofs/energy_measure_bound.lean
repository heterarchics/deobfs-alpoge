module

public import Proofs.approximation_minimal_set
public import Proofs.entropy_approximation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' : Finset Nat_index_type} {x x' : path_2 Nat_index_type} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def split_pair_action (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : hypothesis_bundle_cocycle_weight_difference (I ∪ I') j) :
    hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j :=
  ((g c).1 • ω.residue_map_abbrev subset_union_left, (g c).2 • ω.residue_map_abbrev subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_pair_action_injective (c : Fin m) : Function.Injective (split_pair_action g c : hypothesis_bundle_cocycle_weight_difference (I ∪ I') j → _) := fun _ _ h =>
  hypothesis_bundle_cocycle_weight_difference.split_function_injective subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem perm_eval_eq_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : tree_node_tree_pullback_submodule Nat_index_type) (ω ω' : hypothesis_bundle_cocycle_weight_difference I j) :
    (σ • ω).approximation_step_frobenius_approximation_convergence Y = (σ • ω').approximation_step_frobenius_approximation_convergence Y ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y := by
  rw [hypothesis_bundle_cocycle_weight_difference.perm_smul_eval, hypothesis_bundle_cocycle_weight_difference.perm_smul_eval]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem evaluation_decomposition_delta_kernel_encoding (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : hypothesis_bundle_cocycle_weight_difference (I ∪ I') j) :
    ω.approximation_step_frobenius_approximation_convergence (x.add x' e) = ω'.approximation_step_frobenius_approximation_convergence (x.add x' e) ↔ (split_pair_action g c ω).1.approximation_step_frobenius_approximation_convergence (x e) = (split_pair_action g c ω').1.approximation_step_frobenius_approximation_convergence (x e) ∧
      (split_pair_action g c ω).2.approximation_step_frobenius_approximation_convergence (x' e) = (split_pair_action g c ω').2.approximation_step_frobenius_approximation_convergence (x' e) := by
  rw [add_is_infimum he, hypothesis_bundle_cocycle_weight_difference.eval_inf_decomposition_indexed_norm_entropy_fiber_2 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (perm_eval_eq_iff _ _ _ _).symm (perm_eval_eq_iff _ _ _ _).symm

def energy_vector (E : Finset ℝ) (j : ℕ) (e : E) : euclidean_plane := !₂[e * kernel_weight j, 0]

structure tendsto_cubic_bound (I I' : Finset Nat_index_type) (E : Finset ℝ) (x x' : path_2 Nat_index_type) : Prop where
  on : is_valid_indexed_element I x
  h_valid_index : is_valid_indexed_element I' x'
  sub : common_energy_set_of_element x ⊆ E
  sub' : common_energy_set_of_element x' ⊆ E
  sub_add : common_energy_set_of_element (x.add x') ⊆ E

private theorem measure_bound (hx : x.exact_normal_structure) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    witt_congruence_pair (R * kernel_weight j) (extended_state_with_energy_construction I j x E) (canonical_energy_state I j x) :=
  existence_of_approximate_refinement hx (opaque_theorem_2 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (positivity_entropy_determinant_bounds j).le

private theorem norm_bound_single (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (extended_state_with_energy_construction I j x E).max_distance ≤ R * kernel_weight j :=
  bound_by_R hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem norm_bound_product_delta_kernel_encoding (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((extended_state_with_energy_construction I j x E).mul (extended_state_with_energy_construction I' j x' E)).max_distance ≤ R * kernel_weight j :=
  (weighted_family.mul_norm_eq_max _ _).trans_le (max_le (norm_bound_single hR hE) (norm_bound_single hR hE))

private theorem main_inequality_forward (h : tendsto_cubic_bound I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j) × Fin n → hypothesis_bundle_cocycle_weight_difference (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, split_pair_action g (φ β).2 (φ β).1 = β.1)
    (hδ : |scaled_entropy_integral (x.add x') (I ∪ I') j - (scaled_entropy_integral x I j + scaled_entropy_integral x' I' j)| ≤ δ) (c : ℝ) :
    bounded_approximation_condition_delta_kernel_encoding φ (Fin m) (energy_vector E j) δ (R * kernel_weight j) (((canonical_energy_state I j x).mul (canonical_energy_state I' j x')).up c)
      ((canonical_energy_state (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((construction_monotone_in_finset h.sub).mul (construction_monotone_in_finset h.sub')).up le_rfl, ?_,
    (measure_bound (h.on.add h.h_valid_index).1.1 hE).up c, norm_bound_product_delta_kernel_encoding hR hE, norm_bound_single (x := x.add x') (I := I ∪ I') hR hE⟩
  refine approximation_sufficient_condition hφ (fun β => (φ β).2) _ (((has_property_one _ _ _ _).mul (has_property_one _ _ _ _)).up c)
    ((has_property_one _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.approximation_step_frobenius_approximation_convergence (x.add x' e) = (φ β').1.approximation_step_frobenius_approximation_convergence (x.add x' e) →
        β.1.1.approximation_step_frobenius_approximation_convergence (x e) = β'.1.1.approximation_step_frobenius_approximation_convergence (x e) ∧ β.1.2.approximation_step_frobenius_approximation_convergence (x' e) = β'.1.2.approximation_step_frobenius_approximation_convergence (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (evaluation_decomposition_delta_kernel_encoding h.on h.h_valid_index (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -scaled_entropy_integral x I j + -scaled_entropy_integral x' I' j + c ≤ -scaled_entropy_integral (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem main_inequality_reverse (h : tendsto_cubic_bound I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : hypothesis_bundle_cocycle_weight_difference (I ∪ I') j × Fin m → (hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = split_pair_action g β.2 β.1)
    (hδ : |scaled_entropy_integral (x.add x') (I ∪ I') j - (scaled_entropy_integral x I j + scaled_entropy_integral x' I' j)| ≤ δ) (c : ℝ) :
    bounded_approximation_condition_delta_kernel_encoding φ (Fin m) (energy_vector E j) δ (R * kernel_weight j) ((canonical_energy_state (I ∪ I') j (x.add x')).up c)
      (((canonical_energy_state I j x).mul (canonical_energy_state I' j x')).up c) := by
  refine ⟨_, _, (construction_monotone_in_finset h.sub_add).up le_rfl, ?_,
    ((measure_bound h.on.1.1 hE).mul (measure_bound h.h_valid_index.1.1 hE)).up c, norm_bound_single (x := x.add x') (I := I ∪ I') hR hE,
    norm_bound_product_delta_kernel_encoding hR hE⟩
  refine approximation_sufficient_condition hφ (fun β => β.2) _ ((has_property_one _ _ _ _).up c)
    (((has_property_one _ _ _ _).mul (has_property_one _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (evaluation_decomposition_delta_kernel_encoding (g := g) h.on h.h_valid_index (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -scaled_entropy_integral (x.add x') (I ∪ I') j + c ≤ -scaled_entropy_integral x I j + -scaled_entropy_integral x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem existence_compatible_decomposition (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → path_2 Nat_index_type × path_2 Nat_index_type)
    (hz : ∀ i, is_valid_indexed_element I (z i).1 ∧ is_valid_indexed_element I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, tendsto_cubic_bound I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |scaled_entropy_integral ((z i).1.add (z i).2) (I ∪ I') j -
        (scaled_entropy_integral (z i).1 I j + scaled_entropy_integral (z i).2 I' j)| ≤ C * (kernel_weight j * (j + 1)) := by
  choose C hC using fun i => subadditivity_error_bound hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => common_energy_set_of_element (z i).1 ∪ common_energy_set_of_element (z i).2 ∪ common_energy_set_of_element ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => common_energy_set_of_element (z i).1 ∪ common_energy_set_of_element (z i).2 ∪ common_energy_set_of_element ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact minimal_set_positive hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := positivity_entropy_determinant_bounds j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_inequality_basic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_power_bound_delta_kernel_encoding {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem exp_log_asymptotic_bound {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (kernel_weight j * (j + 1))) +
      2 * Real.pi * (R * kernel_weight j) * (C' * (j + 1)) + 14 * (R * kernel_weight j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (times_n_tends_to_zero.const_mul (2 * C))).add
    (times_n_tends_to_zero.const_mul (2 * Real.pi * R * C'))).add (tendsto_second_component_zero.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem opaque_theorem_4 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (path_2 Nat_index_type × path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type × path_2 Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, h_good_regime⟩ := existence_compatible_decomposition hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := approximate_product_decomposition (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have pair_to_index : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using pair_to_index.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (pair_to_index.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), exp_log_asymptotic_bound hη f₁ C R C' L,
    exp_log_asymptotic_bound hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists hj'
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists ((card_le_card subset_union_left).trans hj')
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists ((card_le_card subset_union_right).trans hj')
  let S : hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j → Finset (Fin n) := fun y => {c | ∃ ω, split_pair_action g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, split_pair_action g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j := Classical.arbitrary _
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have quadratic_form_real_part_nonnegativity : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have := Fin.pos_iff_nonempty.1 quadratic_form_real_part_nonnegativity
  have h_choose_r : 0 ≤ R * kernel_weight j := mul_nonneg hR (positivity_entropy_determinant_bounds j).le
  have hq : ∀ e, ‖energy_vector E j e‖ ≤ R * kernel_weight j := fun e => (norm_of_two_element_vector _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (positivity_entropy_determinant_bounds j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (positivity_entropy_determinant_bounds j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_power_bound_delta_kernel_encoding quadratic_form_real_part_nonnegativity hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := injective_embedding_from_bounded_fiber (split_pair_action g) split_pair_action_injective S hS fun y => (hcov' y).2
    refine (bounded_approximation_inequality F hφ h_choose_r hq
      (fun k => main_inequality_reverse (h_good_regime (.inl k)).1 hR hE hφ hg ((h_good_regime (.inl k)).2 j hj') _)
      (fun i => main_inequality_reverse (h_good_regime (.inr i)).1 hR hE hφ hg ((h_good_regime (.inr i)).2 j hj') _) m
      (log_inequality_basic (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := injective_embedding_from_surjective_cover (split_pair_action g) S hS fun y => (hcov' y).1
    refine (bounded_approximation_inequality F hφ h_choose_r hq
      (fun k => main_inequality_forward (h_good_regime (.inl k)).1 hR hE hφ hg ((h_good_regime (.inl k)).2 j hj') _)
      (fun i => main_inequality_forward (h_good_regime (.inr i)).1 hR hE hφ hg ((h_good_regime (.inr i)).2 j hj') _) m
      (log_inequality_basic (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
