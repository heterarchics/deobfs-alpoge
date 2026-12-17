module

public import Proofs.measurable_function_basics
public import Proofs.sl2_filtered_module
import Proofs.periodic_function_digit_truncation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds periodic_function_ring
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {X : Type} [MeasurableSpace X]

def equivariant_projection {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def filtration_pair.bounded_lattice_approximation (N : filtration_pair M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, countably_valued_measurable f → equivariant_projection p D f → good_shift_structure (N.of_Over_pair f) y y (c / (p : ℝ) ^ D)

namespace filtration_pair.bounded_lattice_approximation
variable {N N' : filtration_pair M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem zero_base_norm_bound_properties (h : N.good_matrix_predicate y) : N.bounded_lattice_approximation p D 0 y := fun f _ _ =>
    by simpa using good_shift_structure.stab_self_zero fun a => filtration_pair.stab_of_distinguished (n := N) (h a) f
theorem mono (h : N.bounded_lattice_approximation p D c y) (hc : c ≤ c') : N.bounded_lattice_approximation p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem neg_2 (h : N.bounded_lattice_approximation p D c y) : N.neg_2.bounded_lattice_approximation p D c y := fun f hf hp => by
  rw [filtration_pair.eq_neg_filtration_pair_tov_chain]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.bounded_lattice_approximation p D c y) (h' : N.bounded_lattice_approximation p D c' y') : N.bounded_lattice_approximation p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem Z_satisfies_relation (h : N.bounded_lattice_approximation p D c y) (h' : witt_congruence_pair y y' (c' / (p : ℝ) ^ D)) : N.bounded_lattice_approximation p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).add_left_near_invariant_condition h').add_right_2 h'.symm using 1
  ring
theorem lift_mul_invariance (h : N.bounded_lattice_approximation p D c y) {u : (weighted_family M)ˣ} (hu : N.commutes_with_all_tovs u.1) : N.bounded_lattice_approximation p D c (units_to_order_iso_sub u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem equivariant_norm_bound_properties {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) : (N.map h).bounded_lattice_approximation p D c (transported_element h y) ↔
    N.bounded_lattice_approximation p D c y := by simp only [filtration_pair.bounded_lattice_approximation, ← filtration_pair.hom_commutes_with, transported_eq]
theorem of_stab (hy : N'.good_matrix_predicate y) (h₁ : N'.good_matrix_predicate N.up) (h₂ : N'.good_matrix_predicate N.bounded_of_succ) 
    (h : N.bounded_lattice_approximation p D c (y ⊞₂ N'.up)) : N.bounded_lattice_approximation p D c y := fun f hf hp =>
  (h f hf hp).of_stab N'.weight_inverse_exists hy hy (filtration_pair.iff_stab_step.1 (filtration_pair.of_filtration_pair_tov_chain_2 (n := N') (m := N) h₁ h₂ f)).2
end filtration_pair.bounded_lattice_approximation

section Cell
variable {C : measure_cell_structure X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : measurable_sq_integrable C h₁) (H₂ : measurable_sq_integrable C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem measurable_sq_integrable.add : measurable_sq_integrable C (h₁ + h₂) := ⟨H₁.measurable_coe_x.add H₂.measurable_coe_x, H₁.mem.add H₂.mem⟩
include H₁ in
theorem measurable_sq_integrable.mul (a : ℝ) : measurable_sq_integrable C fun x => a * h₁ x := ⟨H₁.measurable_coe_x.const_mul a, H₁.mem.const_mul a⟩
theorem product_filtration_bound_module_map_teichmuller (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : countably_valued_measurable φ) (p₁ : ∀ b, equivariant_projection p D fun a => φ (a, b))
    (p₂ : ∀ a, equivariant_projection p D fun b => φ (a, b)) :
    good_shift_structure (simple_func_integral C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : countably_valued_measurable (1 : ℝ → K) ∧ equivariant_projection p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have real_span_lie : ∀ T : Set ℝ, MeasurableSet T → countably_valued_measurable (T.indicator (1 : ℝ → K) ∘ truncated_composition_in_kernel p D) ∧ equivariant_projection p D
      (T.indicator (1 : ℝ → K) ∘ truncated_composition_in_kernel p D) :=
    fun T hT => ⟨(countably_valued_measurable.pred_dom_indicator hT).comp (measurable_periodic_function_ring p D), (periodic_x p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (truncated_composition_in_kernel p D (h₁ x), truncated_composition_in_kernel p D (h₂ x)) from
    funext fun x => (periodic_f_invariant_under (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (periodic_f_invariant_under (f := fun a => φ (a, truncated_composition_in_kernel p D (h₂ x))) (p₁ _) _).symm]
  refine measurable_composition_property
    (S := {F | ∃ f g : ℝ → K, countably_valued_measurable f ∧ equivariant_projection p D f ∧ countably_valued_measurable g ∧ equivariant_projection p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurable_from_indicators fun T hT =>
        ⟨T.indicator 1 ∘ truncated_composition_in_kernel p D, 1, (real_span_lie T hT).1, (real_span_lie T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => truncated_composition_in_kernel p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurable_from_indicators fun T hT =>
        ⟨1, T.indicator 1 ∘ truncated_composition_in_kernel p D, one.1, one.2, (real_span_lie T hT).1, (real_span_lie T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => truncated_composition_in_kernel p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, growth_subalgebra, rfl⟩ _ ⟨f', g', hf', pf', hg', h_fin_equiv, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (growth_subalgebra a) (h_fin_equiv a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.measurable_coe_x).map₂ (hg.comp H₂.measurable_coe_x) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, growth_subalgebra, rfl⟩
    rw [integral_mul_module_map_teichmuller (hf.comp H₁.measurable_coe_x) (hg.comp H₂.measurable_coe_x), ← factors_through_composition H₁ hf, ← factors_through_composition H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg growth_subalgebra)
theorem add_filtration (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y) :
    (element_from_sq_integrable (H₁.add H₂)).bounded_lattice_approximation p D (c + c') y := fun f hf hp => by
  rw [factors_through_composition _ hf]
  exact product_filtration_bound_module_map_teichmuller H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem torsion_filtration_bound (hp : p ≠ 0) (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y)
    (t : Kˣ) :
    witt_congruence_pair (units_to_order_iso_sub ((element_from_sq_integrable (H₁.add H₂)).tor p D t) • y)
      (units_to_order_iso_sub ((element_from_sq_integrable H₁).tor p D t * (element_from_sq_integrable H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => floor_scaled_power_filtration_pair_tov_chain p D (q.1 + q.2) - floor_scaled_power_filtration_pair_tov_chain p D q.1 - floor_scaled_power_filtration_pair_tov_chain p D q.2
  have property_embedding_monotone_in_R : countably_valued_measurable e := (((is_simple_periodic_function_ring p D).comp (measurable_fst.add measurable_snd)).map₂
    ((is_simple_periodic_function_ring p D).comp measurable_fst) (· - ·)).map₂
    ((is_simple_periodic_function_ring p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, good_shift_structure (simple_func_integral C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => product_filtration_bound_module_map_teichmuller H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (property_embedding_monotone_in_R.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, shift_by_one hq, shift_by_one hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, shift_by_one hq, shift_by_one hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : countably_valued_measurable f := (property_embedding_monotone_in_R.comp (H₁.measurable_coe_x.prodMk H₂.measurable_coe_x)).map (t ^ ·)
  have s : countably_valued_measurable fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := (is_simple_periodic_function_ring p D).map _
  set T := (element_from_sq_integrable H₁).tor p D t * (element_from_sq_integrable H₂).tor p D t
  set T₀ := (element_from_sq_integrable (H₁.add H₂)).tor p D t
  have s2 : countably_valued_measurable ((fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) ∘ h₁ * (fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) ∘ h₂) :=
    (s.comp H₁.measurable_coe_x).map₂ (s.comp H₂.measurable_coe_x) (· * ·)
  have key : T₀.1 = T.1 * simple_func_integral C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, filtration_pair.tor_coe, factors_through_composition _ s]
    rw [← integral_mul_module_map_teichmuller (s.comp H₁.measurable_coe_x) (s.comp H₂.measurable_coe_x),
      ← integral_mul_module_map_teichmuller s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (weighted_family M)ˣ := T⁻¹ * T₀
  have hu : u.1 = simple_func_integral C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (iff_conj_pair.2 ⟨?_, ?_⟩).smul (units_to_order_iso_sub T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact unit_inverse_lift hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem mul_shift_filtration (hp : p ≠ 0) (e : ℕ) (F : (element_from_sq_integrable (H₁.mul ((p : ℝ) ^ e))).bounded_lattice_approximation p D c y) :
    (element_from_sq_integrable H₁).bounded_lattice_approximation p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : countably_valued_measurable fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [factors_through_composition _ hs] at g
  rw [factors_through_composition _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem derivative_approximation_implies_bound (p : ℕ) [Fact p.Prime] [CharP K p] {N : filtration_pair M} {y : M.F}
    (h : ∀ j i : ℕ, good_shift_structure (N.of_Over_pair fun a => binomial_coefficient_seq K (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.bounded_lattice_approximation p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ truncated_composition_in_kernel p D from funext fun a => (periodic_f_invariant_under hper a).symm]
  refine measurable_composition_property (S := periodic_composed_function_set K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (polynomial_set_closed_under_mul hp.ne_zero D)
    ?_ ?_ (truncation_measurable hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (is_simple_periodic_function_ring _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, co_intertwining⟩ := periodic_function_fourier_expansion p k hg
  refine (span_preserves_properties
    (S := {F | ∃ i < p ^ k, F = fun a => binomial_coefficient_seq K (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (is_simple_periodic_function_ring _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ floor_scaled_power_filtration_pair_tov_chain p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => binomial_coefficient_seq K (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p (D + k) a) from funext fun a => by simp [co_intertwining]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def eventually_bounded_family (N : filtration_pair M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.bounded_lattice_approximation p D c (y D i)
namespace eventually_bounded_family
variable {N N' : filtration_pair M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem zero_base_norm_bound_properties (h : ∀ D i, N.good_matrix_predicate (y D i)) : eventually_bounded_family N p y := ⟨0, .of_forall fun D i =>
    filtration_pair.bounded_lattice_approximation.zero_base_norm_bound_properties (h D i)⟩
theorem neg_2 (h : eventually_bounded_family N p y) : eventually_bounded_family N.neg_2 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).neg_2
theorem box (h : eventually_bounded_family N p y) (h' : eventually_bounded_family N p y') : eventually_bounded_family N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem eventually_bounded_equiv (h : eventually_bounded_family N p y) (h' : same_charpoly_under_rep p y y') : eventually_bounded_family N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).Z_satisfies_relation (hD.2 i)⟩
theorem lift_mul_invariance (h : eventually_bounded_family N p y) {u : ℕ → ι → (weighted_family M)ˣ} (hu : ∀ D i, N.commutes_with_all_tovs (u D i).1) :
    eventually_bounded_family N p fun D i => units_to_order_iso_sub (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).lift_mul_invariance (hu D i)
theorem comp (h : eventually_bounded_family N p y) (f : ℕ → ι' → ι) : eventually_bounded_family N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_finite_fibers_x {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, eventually_bounded_family N p fun D (i : {i // f i = j}) => y D i) : eventually_bounded_family N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end eventually_bounded_family

end entropy_decomposition_determinant.module_map_teichmuller
