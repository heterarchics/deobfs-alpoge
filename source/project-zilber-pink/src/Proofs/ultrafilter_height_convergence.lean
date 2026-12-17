module
public import Proofs.ultrafilter_limit_independence_2
import Proofs.transport_measure_bounds
import Proofs.locally_computable_product_measure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
open entropy_asymptotic_bounds transport_measure_bounds
variable {R : ultrafilter_growth_data} {κ τ : Type} [Fintype κ] [Fintype τ]
structure height_data_structure_ultrafilter_limit_independence (R : ultrafilter_growth_data) (X Y : κ → indexed_integer_family_abbrev) (W : τ → indexed_integer_family_abbrev) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  indexed_family_indep : R.indexed_family_independence (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  image_of_X_in_quotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  h_eventual_log_bound : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)
  sequence_growth : R.sequence_growth_bounds y
  size : R.sequence_growth_bounds fun i => x i + Real.log (u i)
variable {X Y : κ → indexed_integer_family_abbrev} {W : τ → indexed_integer_family_abbrev} {x y w u}
private theorem height_data_structure_ultrafilter_limit_independence.log_u_over_J_tendsto_ultrafilter_limit_independence_3 (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.sequence_growth.2
  refine bounded_seq_converges_along_R_U (C := c) ?_
  filter_upwards [h.h_eventual_log_bound, hc, log_J_eventually_ge_one_transport_measure_bounds_3 (R := R), eventually_j_positive] with i hu hy hl left_kernel_of_one_minus_eps
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 left_kernel_of_one_minus_eps.le), div_le_iff₀ left_kernel_of_one_minus_eps]
  linarith [hu.2]
private theorem height_data_structure_ultrafilter_limit_independence.x_over_J_tendsto_ultrafilter_limit_independence_3 (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms y)) := by
  have := h.sequence_growth.limit_converges_to_c.add ((log_over_J_tends_to_zero (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.image_of_X_in_quotient] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem height_data_structure_ultrafilter_limit_independence.z_plus_log_u_over_J_tendsto (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) :=
  (hz.add h.log_u_over_J_tendsto_ultrafilter_limit_independence_3).congr fun _ => (add_div _ _ _).symm
private theorem height_data_structure_ultrafilter_limit_independence.z_minus_log_u_over_J_tendsto (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) :=
  (hz.sub h.log_u_over_J_tendsto_ultrafilter_limit_independence_3).congr fun _ => (sub_div _ _ _).symm
private theorem height_data_structure_ultrafilter_limit_independence.basic_open_set (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.h_eventual_log_bound, h.image_of_X_in_quotient, eventually_j_positive, log_J_eventually_ge_one_transport_measure_bounds_3] with i hu hx left_kernel_of_one_minus_eps hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log left_kernel_of_one_minus_eps] at h1
  refine ⟨left_kernel_of_one_minus_eps, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log left_kernel_of_one_minus_eps, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps, sq]
private theorem height_data_structure_ultrafilter_limit_independence.eventual_u_exp_y_bounds (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.basic_open_set] with i ⟨left_kernel_of_one_minus_eps, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem height_data_structure_ultrafilter_limit_independence.eventual_u_exp_x_bounds (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.log_u_over_J_tendsto_ultrafilter_limit_independence_3.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (log_over_J_tends_to_zero (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.basic_open_set, h1, h2] with i ⟨left_kernel_of_one_minus_eps, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ left_kernel_of_one_minus_eps] at h1
  rw [div_lt_iff₀ left_kernel_of_one_minus_eps] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem height_data_structure_ultrafilter_limit_independence.y_plus_log_u_property (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : R.sequence_growth_bounds fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.sequence_growth.1, h.basic_open_set] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.image_of_X_in_quotient, h.basic_open_set] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem one_smul_id (Z : indexed_integer_family_abbrev) : ring_hom_agreement_on_vanishing_elements (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem height_data_structure_ultrafilter_limit_independence.shifted_linear_combination_property (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) (k : κ) :
    R.equidistribution_bound_probabilistic_independence_bounds (X k + ring_hom_agreement_on_vanishing_elements u • Y k) fun i => y i + Real.log (u i) := by
  have := linear_combination_transport_measure_bounds h.indexed_family_indep (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventual_u_exp_x_bounds h.y_plus_log_u_property
  rw [one_smul_id, add_comm] at this
  exact this
theorem height_data_structure_ultrafilter_limit_independence.scaled_subspace_membership (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) (k : κ) :
    R.equidistribution_bound_probabilistic_independence_bounds (ring_hom_agreement_on_vanishing_elements u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := linear_combination_transport_measure_bounds h.indexed_family_indep (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventual_u_exp_y_bounds h.size
  rw [one_smul_id] at this
  exact this
theorem height_data_structure_ultrafilter_limit_independence.rank_log_shift_identities (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (u i)) ≤ R.weight_function_sieve_bilinear_intersection_axioms y ∧ R.weight_function_sieve_bilinear_intersection_axioms x = R.weight_function_sieve_bilinear_intersection_axioms y ∧
    R.weight_function_sieve_bilinear_intersection_axioms (fun i => x i + Real.log (u i)) = R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (u i)) ∧
    R.weight_function_sieve_bilinear_intersection_axioms (fun i => y i + Real.log (u i)) = R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.log_u_over_J_tendsto_ultrafilter_limit_independence_3 h.sequence_growth.limit_converges_to_c ?_, ultralimit_unique h.x_over_J_tendsto_ultrafilter_limit_independence_3,
    ultralimit_unique (h.z_plus_log_u_over_J_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_3), ultralimit_unique (h.z_plus_log_u_over_J_tendsto h.sequence_growth.limit_converges_to_c)⟩
  filter_upwards [h.h_eventual_log_bound, h.basic_open_set] with i hu ⟨left_kernel_of_one_minus_eps, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) left_kernel_of_one_minus_eps.le
theorem height_data_structure_ultrafilter_limit_independence.sum_elim_relation_preservation (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    R.submodule_extension_structure (Sum.elim (fun k => X k + ring_hom_agreement_on_vanishing_elements u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
        (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)) fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.indexed_family_independence (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.indexed_family_indep.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := sum_elim_transport_measure_bounds hc h.eventual_u_exp_x_bounds (h.z_plus_log_u_over_J_tendsto h.sequence_growth.limit_converges_to_c) (h.z_minus_log_u_over_J_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_3)
  rw [show (fun k => X k + ring_hom_agreement_on_vanishing_elements u • Y k) = fun k => ring_hom_agreement_on_vanishing_elements u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem height_data_structure_ultrafilter_limit_independence.height_data_uX_plus_Y (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    R.submodule_extension_structure (Sum.elim (fun k => ring_hom_agreement_on_vanishing_elements u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
        (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)) fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) :=
  sum_elim_transport_measure_bounds h.indexed_family_indep h.eventual_u_exp_y_bounds (h.z_plus_log_u_over_J_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_3) (h.z_minus_log_u_over_J_tendsto h.sequence_growth.limit_converges_to_c)
theorem coprime_product_local_condition {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i))
    (fromBlocks_2 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.modular_uniform_product Z fun α i => ∏ b with c b = fromBlocks_2 α, Q b i) :
    ∃ H : κ → Set ideal_saturation_main_theorems, simultaneously_diagonalizable H ∧ ∀ b, ∀ g ∈ H b, ∀ α, fromBlocks_2 α = c b → R.SubmoduleRelation (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : ideal_saturation_main_theorems := fun i => if hi : P i then (euclidean_realization_existence fromBlocks_2 c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun b i => {α | fromBlocks_2 α = c b}.toFinset.image fun α => probabilistic_independence_bounds.trace_JAJA (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : exists_renaming_subgroup).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine negligible_vs_inverse_J.mono' (negligible_vs_inverse_J.small_scalar_mul hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (euclidean_realization_existence fromBlocks_2 c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (euclidean_realization_existence fromBlocks_2 c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (probabilistic_independence_bounds.trace_JAJA (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
