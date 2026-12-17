module

public import Proofs.simple_func_measurable
public import Proofs.graded_ring_sl2_structure
import Proofs.periodic_function_expansion

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds periodic_function_ring
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {X : Type} [MeasurableSpace X]

def approx_condition_B {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem approx_condition_B.periodic_function_shift {β : Type} {p D : ℕ} {f : ℝ → β} (hf : approx_condition_B p D f) (a : ℝ) : f (lift_to_residue_field p D a) = f a :=
  periodic_function_invariant_under_fractional_part hf a

def filtration_pair.bounded_lattice_approximation (N : filtration_pair M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, countably_valued_measurable f → approx_condition_B p D f → good_shift_structure (N.over_of_apply f) y y (c / (p : ℝ) ^ D)

namespace filtration_pair.bounded_lattice_approximation
variable {N N' : filtration_pair M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem norm_at_zero_bound (h : N.is_orthogonal_all_levels y) : N.bounded_lattice_approximation p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact good_shift_structure.zero_of_stab fun a => stab_lift (h a) f
theorem mono (h : N.bounded_lattice_approximation p D c y) (hc : c ≤ c') : N.bounded_lattice_approximation p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem int_neg_primrec (h : N.bounded_lattice_approximation p D c y) : N.int_neg_primrec.bounded_lattice_approximation p D c y := fun f hf hp => by
  rw [swap_tov_reflects_argument]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.bounded_lattice_approximation p D c y) (h' : N.bounded_lattice_approximation p D c' y') : N.bounded_lattice_approximation p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem of_target (h : N.bounded_lattice_approximation p D c y) (h' : witt_congruence_pair y y' (c' / (p : ℝ) ^ D)) : N.bounded_lattice_approximation p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).trans_near_invariant_condition h'.symm).additivity_of_relation h').mono (le_of_eq (by ring))
theorem stdBasis_2 (h : N.bounded_lattice_approximation p D c y) {u : (weighted_family M)ˣ} (hu : N.commutes_with_all_tovs u.1) : N.bounded_lattice_approximation p D c (units_to_order_iso u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem norm_bound_map_equiv {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) : (N.map h).bounded_lattice_approximation p D c (map_field_element h y) ↔ N.bounded_lattice_approximation p D c y := by
  simp only [filtration_pair.bounded_lattice_approximation, ← map_commutes_with_tov, preserved_under_map_module_map_teichmuller_3]
theorem relation_descend (hy : N'.is_orthogonal_all_levels y) (h₁ : N'.is_orthogonal_all_levels N.up) (h₂ : N'.is_orthogonal_all_levels N.eval_composed_with_w_nonzero) (h : N.bounded_lattice_approximation p D c (y ⊞₂ N'.up)) :
    N.bounded_lattice_approximation p D c y :=
  fun f hf hp => (h f hf hp).relation_descend N'.H_dominates_image hy hy (mem_iff_stab_up_and_down_steps.1 (mem_of_stab_up_down_and_function h₁ h₂ f)).2
end filtration_pair.bounded_lattice_approximation

section Cell
variable {C : measure_cell_structure X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : measurable_sq_integrable C h₁) (H₂ : measurable_sq_integrable C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem measurable_sq_integrable.add : measurable_sq_integrable C (h₁ + h₂) := ⟨H₁.lp_element_measurable.add H₂.lp_element_measurable, H₁.mem.add H₂.mem⟩
include H₁ in
theorem measurable_sq_integrable.mul (a : ℝ) : measurable_sq_integrable C fun x => a * h₁ x := ⟨H₁.lp_element_measurable.const_mul a, H₁.mem.const_mul a⟩
theorem bilinear_pairing_bound (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y) {φ : ℝ × ℝ → K} (hφ : countably_valued_measurable φ)
    (p₁ : ∀ b, approx_condition_B p D fun a => φ (a, b)) (p₂ : ∀ a, approx_condition_B p D fun b => φ (a, b)) :
    good_shift_structure (simple_func_integral C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (countably_valued_measurable f ∧ approx_condition_B p D f) ∧ (countably_valued_measurable g ∧ approx_condition_B p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : countably_valued_measurable (1 : ℝ → K) ∧ approx_condition_B p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, countably_valued_measurable f ∧ approx_condition_B p D f → countably_valued_measurable g ∧ approx_condition_B p D g → countably_valued_measurable (f * g) ∧ approx_condition_B p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      countably_valued_measurable (T.indicator (1 : ℝ → K) ∘ lift_to_residue_field p D) ∧ approx_condition_B p D (T.indicator (1 : ℝ → K) ∘ lift_to_residue_field p D) :=
    fun T hT => ⟨(countably_valued_measurable.indicator_constant hT).comp (fractional_part_measurable p D),
      fun a => congrArg (T.indicator 1) (fractional_part_periodic p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (lift_to_residue_field p D (h₁ x), lift_to_residue_field p D (h₂ x)) :=
    funext fun x => (((p₁ _).periodic_function_shift _).trans ((p₂ _).periodic_function_shift _)).symm
  rw [e]
  refine simpson_and_support_composition (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.lp_element_measurable).map₂ (hg.1.comp H₂.lp_element_measurable) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [simple_func_integral_mul (hf.1.comp H₁.lp_element_measurable) (hg.1.comp H₂.lp_element_measurable), ← evaluation_via_composition H₁ hf.1, ← evaluation_via_composition H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (setRingFromFunctions S)) (measurable_from_indicator_condition fun T hT => ?_)
      (measurable_from_indicator_condition fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem norm_bound_sum (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y) : (element_from_sq_integrable (H₁.add H₂)).bounded_lattice_approximation p D (c + c') y := by
  intro f hf hp
  rw [evaluation_via_composition _ hf]
  have hφ : countably_valued_measurable fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, approx_condition_B p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, approx_condition_B p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := bilinear_pairing_bound H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem torsion_point_approximation (hp : p ≠ 0) (F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y) (F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c' y) (t : Kˣ) :
    witt_congruence_pair (units_to_order_iso ((element_from_sq_integrable (H₁.add H₂)).tor p D t) • y) (units_to_order_iso ((element_from_sq_integrable H₁).tor p D t * (element_from_sq_integrable H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (floor_scaled_power_filtration_pair_tov_chain p D (q.1 + q.2) - floor_scaled_power_filtration_pair_tov_chain p D q.1 - floor_scaled_power_filtration_pair_tov_chain p D q.2)
  have hψ : countably_valued_measurable ψ := (countably_valued_measurable.simple_func_int_valued ((((floor_function_measurable p D).comp measurable_add).sub
    ((floor_function_measurable p D).comp measurable_fst)).sub ((floor_function_measurable p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, approx_condition_B p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, floor_function_shift hq, floor_function_shift hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, approx_condition_B p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, floor_function_shift hq, floor_function_shift hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => bilinear_pairing_bound H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : countably_valued_measurable fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.lp_element_measurable.prodMk H₂.lp_element_measurable)
  have tor : countably_valued_measurable fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := (floor_function_is_simple p D).map ((t : K) ^ ·)
  set T := (element_from_sq_integrable H₁).tor p D t * (element_from_sq_integrable H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (element_from_sq_integrable (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = simple_func_integral C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [filtration_pair.tor_coe]
    rw [evaluation_via_composition _ tor, evaluation_via_composition _ tor, evaluation_via_composition _ tor, ← simple_func_integral_mul (tor.comp H₁.lp_element_measurable) (tor.comp H₂.lp_element_measurable),
      ← simple_func_integral_mul (by exact (tor.comp H₁.lp_element_measurable).map₂ (tor.comp H₂.lp_element_measurable) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine witt_congruence_pair.smul _ (unit_action_iff_pair.2 ?_)
  rw [unit_inverse_coefficient hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem norm_bound_mul_shift (hp : p ≠ 0) (e : ℕ) (F : (element_from_sq_integrable (H₁.mul ((p : ℝ) ^ e))).bounded_lattice_approximation p D c y) :
    (element_from_sq_integrable H₁).bounded_lattice_approximation p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : countably_valued_measurable (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [evaluation_via_composition _ hg, e₁] at h
  rw [evaluation_via_composition _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem binomial_coefficient_bound_module_map_teichmuller (p : ℕ) [Fact p.Prime] [CharP K p] {N : filtration_pair M} {y : M.F}
    (h : ∀ j i : ℕ, good_shift_structure (N.over_of_apply fun a => binomial_coefficient_sequence K (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.bounded_lattice_approximation p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), countably_valued_measurable (g ∘ floor_scaled_power_filtration_pair_tov_chain p j) := fun j g => (floor_function_is_simple p j).map g
  rw [show f = f ∘ lift_to_residue_field p D from funext fun a => (hper.periodic_function_shift a).symm]
  refine simpson_and_support_composition (S := periodic_composed_function_set K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodic_function_set_closed_under_mul (by omega) D) ?_ ?_
    (trunc_measurable hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = binomial_coefficient_sequence K (-1) (-1) i ∘ floor_scaled_power_filtration_pair_tov_chain p (D + k)}
  refine (simpson_and_support_from_span (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, co_intertwining⟩ := periodic_function_artin_witt_vector_expansion p k hg
    have e : g ∘ floor_scaled_power_filtration_pair_tov_chain p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • binomial_coefficient_sequence K (-1) (-1) i ∘ floor_scaled_power_filtration_pair_tov_chain p (D + k) :=
      funext fun a => by simp [co_intertwining]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def uniformly_bounded_sequence (N : filtration_pair M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.bounded_lattice_approximation p D c (y D i)
namespace uniformly_bounded_sequence
variable {N N' : filtration_pair M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem norm_at_zero_bound (h : ∀ D i, N.is_orthogonal_all_levels (y D i)) : uniformly_bounded_sequence N p y :=
  ⟨0, .of_forall fun D i => .norm_at_zero_bound (h D i)⟩
theorem int_neg_primrec (h : uniformly_bounded_sequence N p y) : uniformly_bounded_sequence N.int_neg_primrec p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).int_neg_primrec
theorem box (h : uniformly_bounded_sequence N p y) (h' : uniformly_bounded_sequence N p y') : uniformly_bounded_sequence N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem small_norm_equiv (h : uniformly_bounded_sequence N p y) (h' : approx_convergence p y y') : uniformly_bounded_sequence N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).of_target (hD.2 i)⟩
theorem stdBasis_2 (h : uniformly_bounded_sequence N p y) {u : ℕ → ι → (weighted_family M)ˣ} (hu : ∀ D i, N.commutes_with_all_tovs (u D i).1) :
    uniformly_bounded_sequence N p fun D i => units_to_order_iso (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).stdBasis_2 (hu D i)
theorem comp (h : uniformly_bounded_sequence N p y) (f : ℕ → ι' → ι) : uniformly_bounded_sequence N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem via_predicate_support {J : Type} [Finite J] (f : ι → J) (h : ∀ j, uniformly_bounded_sequence N p fun D (i : {i // f i = j}) => y D i) :
    uniformly_bounded_sequence N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end uniformly_bounded_sequence

end entropy_decomposition_determinant.module_map_teichmuller
