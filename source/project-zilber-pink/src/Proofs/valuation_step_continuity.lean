import Proofs.matrix_eval_uniqueness

open Filter Topology
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

private theorem eval_monotone_of_pointwise_le {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : boolean_formula α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem sup_val_difference_bound {L : Type*} [Lattice L] [valued_lattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf h h')
  linarith [valued_lattice.val_add_modular a a', valued_lattice.val_add_modular b b']

private theorem inf_val_difference_bound {L : Type*} [Lattice L] [valued_lattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (sup_le_sup h h')
  linarith [valued_lattice.val_add_modular a a', valued_lattice.val_add_modular b b']

private theorem tendsto_val_of_monotone_op {L : Type*} [Lattice L] [valued_lattice L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (h_u0_le_u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (boolean_component_weight : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have bound_monotone_exponent := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (boolean_component_weight.sub_const (val v₀)))
  simp only [sub_self, add_zero] at bound_monotone_exponent
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound_monotone_exponent ?_ ?_
  · filter_upwards [h_u0_le_u, hv₀] with ε h h' using valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (mono h h')
  · filter_upwards [h_u0_le_u, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_val_step_right_continuous {L : Type*} [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have h_is_glb : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := valued_complete_lattice.val_iInf_isGLB (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := h_is_glb.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem eval_step_continuity_result : eval_step_continuity := by
  intro α L _ x f b
  have low : ∀ z : boolean_formula α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact eval_monotone_of_pointwise_le (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_val_step_right_continuous (f a) (b a)
  | sup x y hx hy => exact tendsto_val_of_monotone_op (· ⊔ ·) sup_le_sup sup_val_difference_bound (low x) (low y) hx hy
  | inf x y hx hy => exact tendsto_val_of_monotone_op (· ⊓ ·) inf_le_inf inf_val_difference_bound (low x) (low y) hx hy

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization
