module

public import Proofs.jacobian_normalization_convergence
import Proofs.finsupp_support_identities
import Proofs.divisor_count_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space divisor_weight_renamings
set_option warn.classDefReducibility false
universe u

section boundedness_implies_weighted_bound_for_all_models
variable (P : valuation_model_structure_entropy_decomposition_determinant) {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.exact_normal_structure P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v) (β : κ → ℝ)
include hf boolean_component_weight

private theorem finprod_approx_disjoint {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {a b : κ → path_x pair_index_type_entropy_decomposition_determinant}
    (ha : ∀ i, (a i).is_valid_path I) (hb : ∀ i, (b i).is_valid_path I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).exact_normal_structure := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).exact_normal_structure := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, normed_smul_metric_space.dist_op_right,
      (P.rep.eq_integral_step is_entropy_decomposition_determinant_3 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.tag_submodule_bounded_by_filtration is_entropy_decomposition_determinant_3 P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, boolean_component_weight⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.tag_submodule_bounded_by_filtration is_entropy_decomposition_determinant_3 P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, boolean_component_weight⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.J_at_zero_le_dist is_entropy_decomposition_determinant_3 P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.J_at_zero_le_dist is_entropy_decomposition_determinant_3 P.model (pa i) (pab i)).trans (key i).le
private theorem subset_replacement_norm_bound {m : ℕ} {I : Fin m → Finset pair_index_type_entropy_decomposition_determinant} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : decomposition_data_divisor_weight_renamings I A) (𝓖 : decomposition_data_divisor_weight_renamings I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i j, (x i j).is_valid_path (I j))
    (total : ∀ i, (𝓕.cauchy_approximation 𝓕.s (x i)).norm = (𝓖.cauchy_approximation 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.cauchy_approximation 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.cauchy_approximation 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.cauchy_approximation (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, project_all, hg⟩ := 𝓕.frame_sum_equiv_move 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have sc_from_growth : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have vec_val_fin_to_nat_valued := finprod_approx_disjoint P hf boolean_component_weight β (𝓕.frame_sum_disjoint_complement ht) (fun i => 𝓕.cylinder_map_support (hx i) ht)
    fun i => 𝓕.cylinder_map_support (hx i) sF
  have cone_membership_divisibility := finprod_approx_disjoint P hf boolean_component_weight β (𝓖.frame_sum_disjoint_complement mem) (fun i => 𝓖.cylinder_map_support (hx i) mem)
    fun i => 𝓖.cylinder_map_support (hx i) sc_from_growth
  have mv : f ⟨v, fun i => 𝓖.cauchy_approximation (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.cauchy_approximation t (x i), β⟩ := by
    rw [← hf.f_prime_additive.move ⟨v, fun i => 𝓕.cauchy_approximation t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.cylinder_map_support (hx i) ht⟩, boolean_component_weight⟩ project_all]
    simp [zeta_measure_structure.map_tuples, hg _ (hx _)]
  have nR : ∀ i, (𝓖.cauchy_approximation (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.cauchy_approximation (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := path_x.norm_sq_add_disjoint (𝓕.cylinder_map_support (hx i) ht) (𝓕.cylinder_map_support (hx i) sF) (𝓕.frame_sum_disjoint_complement ht)
    have a2 := path_x.norm_sq_add_disjoint (𝓖.cylinder_map_support (hx i) mem) (𝓖.cylinder_map_support (hx i) sc_from_growth) (𝓖.frame_sum_disjoint_complement mem)
    rw [← 𝓕.frame_sum_split ht, total i] at a1
    rw [← 𝓖.frame_sum_split mem, ← hg _ (hx i), path_x.exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_3 ⟨_, 𝓕.cylinder_map_support (hx i) ht⟩ project_all] at a2
    exact le_of_sq_le_sq (by linarith) (path_x.norm_nonneg_admissible_path_inner_product_3 _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.frame_sum_split ht (x i), funext fun i => 𝓖.frame_sum_split mem (x i)]
  rw [abs_le] at vec_val_fin_to_nat_valued cone_membership_divisibility ⊢
  constructor <;> linarith [vec_val_fin_to_nat_valued.1, vec_val_fin_to_nat_valued.2, cone_membership_divisibility.1, cone_membership_divisibility.2]
omit hf boolean_component_weight in
private theorem tail_weight_norm_bound {m : ℕ} {W : weighted_finset_structure} (c : decomposition_data_entropy_decomposition_determinant m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}
    (hx : ∀ j, (x j).is_valid_path (c.I j)) :
    ((exists_homomorphism_with_evaluation_property W c).cauchy_approximation ((exists_homomorphism_with_evaluation_property W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (exists_homomorphism_with_evaluation_property W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [exists_homomorphism_with_evaluation_property]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(exists_homomorphism_with_evaluation_property W c).frame_sum_norm_sq_frame_sum_constructions_3 hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [exists_homomorphism_with_evaluation_property, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem power_vs_list_norm_bound {m : ℕ} {W : weighted_finset_structure} (c : decomposition_data_entropy_decomposition_determinant m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, approximation_data_divisor_weight_renamings W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant}
    (hx : ∀ i j, (x i j).is_valid_path (c.I j)) :
    |f ⟨v, fun i => W.cauchy_approximation (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.cauchy_approximation (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => eval_scaled_config_pow W c (hx i), funext fun i => eval_pow_eq_scaled_eval W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (subset_replacement_norm_bound P hf boolean_component_weight β (exists_homomorphism_with_evaluation_property W c) (pair_bounded W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [exists_homomorphism_with_evaluation_property] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [pair_bounded] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← eval_scaled_config_pow W c (hx i), ← eval_pow_eq_scaled_eval W c (hx i), W.norm_preserved_by_W, c.pow_ofFn_support (hx i),
      c.norm_pow_eq_list_norm (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    tail_weight_norm_bound c hδ (fun j => (hA j).def_complement_element) (hx i)) two_pos.le
end boundedness_implies_weighted_bound_for_all_models

private theorem ultrafilter_limit_implies_convergence (P : valuation_model_structure_entropy_decomposition_determinant) {f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.exact_normal_structure P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ),
      s.is_basis_x path_x.exact_normal_structure → Tendsto (fun i => f (s.map_tuples (product_eval i).cauchy_approximation)) l (𝓝 (f' s))) :
    jacobian_polynomial_compatibility f' := by
  intro m c ρ κ _ _ _ v x β boolean_component_weight hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.pow_ofFn_support (hx i)).1, boolean_component_weight⟩).sub
    (lim ⟨v, fun i => path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)), β⟩ ⟨fun i => (c.pow_ofFn_support (hx i)).2, boolean_component_weight⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    eventually_exists_approximation (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      power_vs_list_norm_bound P hf boolean_component_weight β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem exists_good_weight_sequence : ∃ W : ℕ → weighted_finset_structure, weighted_finset_structure.field_sieve_data W ∧
    ∀ (P : valuation_model_structure_entropy_decomposition_determinant) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ →
      jacobian_polynomial_compatibility J ∧ ∀ ℓ, ℓ.Prime → jacobian_polynomial_compatibility (Δ ℓ) := by
  exact ⟨product_eval, base_case_weighted_state_sum_convergence, fun P 𝒰 J Δ hl h =>
    ⟨ultrafilter_limit_implies_convergence P P.model.derivative_region hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      ultrafilter_limit_implies_convergence P (P.model.relation_Q_J_Delta_prime_holds hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end entropy_decomposition_determinant
