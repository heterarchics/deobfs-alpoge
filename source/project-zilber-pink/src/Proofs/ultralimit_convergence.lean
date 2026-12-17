module

public import Proofs.lattice_eval_orthogonal
import Proofs.ultrafilter_limit_coupling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

open normed_smul_metric_space
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u}
  [valued_complete_lattice N]
def step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (𝒰 : Ultrafilter I) (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_rat_trunc A) ≤ ε
namespace valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation
variable (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N)
theorem ultralimit_step_formula {x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    step_function_props fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  ultrafilter_limit_structure.satisfies_property_ultrafilter_limit_structure_3 U h
open Classical in
def ultralimit (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : step_function_structure_entropy_decomposition_determinant N :=
  if h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x then
    step_function_structure_entropy_decomposition_determinant.of_exists_and_bound (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.ultralimit_step_formula h)
  else 0
variable {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}
theorem ultralimit_step_eq (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (a : ℝ) :
    (U.ultralimit x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [ultralimit, dif_pos h]
private theorem ultralimit_satisfies_convergence (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : ultrafilter_limit_structure.limit_structure U x (U.ultralimit x) :=
  ⟨h, U.ultralimit_step_eq h⟩
private theorem ultralimit_unique {z : step_function_structure_entropy_decomposition_determinant N} (h : ultrafilter_limit_structure.limit_structure U x z) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x ∧ U.ultralimit x = z :=
  ⟨h.scaled_sequence_is_cauchy, (U.ultralimit_satisfies_convergence h.scaled_sequence_is_cauchy).lift_ae_eq_implies_eq h⟩
theorem ultralimit_respects_ae_equality (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.ultralimit x = U.ultralimit y := by
  by_cases hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x
  · exact (U.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).congr h)).2.symm
  · have hy : ¬step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y := fun hy => hx (ultrafilter_limit_structure.ultrafilter_approximable.congr hy (h.mono fun _ => Eq.symm))
    rw [ultralimit, ultralimit, dif_neg hx, dif_neg hy]
theorem binary_op_continuous (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    Tendsto (fun i => fin_sum_inclusion (x i) (y i)) 𝒰 (𝓝 (fin_sum_inclusion (U.ultralimit x) (U.ultralimit y))) :=
  (U.ultralimit_satisfies_convergence hx).binary_op_continuous (U.ultralimit_satisfies_convergence hy)
theorem lift_distance_convergence (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.ultralimit x) (U.ultralimit y))) :=
  (U.ultralimit_satisfies_convergence hx).lift_distance_convergence (U.ultralimit_satisfies_convergence hy)
theorem tendsto_norm_smul_seq (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    Tendsto (fun i => p_adic_norm_formula (x i)) 𝒰 (𝓝 (p_adic_norm_formula (U.ultralimit x))) :=
  (U.ultralimit_satisfies_convergence hx).tendsto_norm_smul_seq
theorem tendsto_underlying_value (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 (U.ultralimit x).step_mean) :=
  (U.ultralimit_satisfies_convergence hx).tendsto_underlying_value
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.monotone_bounded_in_class (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).is_rat_trunc A = x i) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_approximable
    (h : ∀ ε > 0, ∃ y, step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x :=
  ultrafilter_limit_structure.ultrafilter_approximable.bounded_of_approximable h
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.ultraconvergent_congr {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L' i)}
    (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).measure_m_equals_opaque_constant = (x i).measure_m_equals_opaque_constant) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' :=
  ultrafilter_limit_structure.ultrafilter_approximable.ultraconvergent_congr hx h
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).measure_m_equals_opaque_constant = μ) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x :=
  ultrafilter_limit_structure.ultrafilter_approximable.bounded_of_constant_measure h
theorem lim_add_x (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => x i ⊞₂ y i) ∧ U.ultralimit (fun i => x i ⊞₂ y i) = U.ultralimit x ⊞₂ U.ultralimit y :=
  U.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).box (U.ultralimit_satisfies_convergence hy))
theorem lim_smul (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => t i • x i) ∧ U.ultralimit (fun i => t i • x i) = τ • U.ultralimit x :=
  U.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).smul ht)
theorem ultrafilter_limit_apply (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => (x i).translate_step (c i)) ∧
      U.ultralimit (fun i => (x i).translate_step (c i)) = (U.ultralimit x).translate_step γ :=
  U.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).translate_step hc)
theorem ultrafilter_limit_of_constant_family (S : ∀ i, L i) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => step_function_structure_entropy_decomposition_determinant.lift_equiv (S i)) ∧ U.ultralimit (fun i => step_function_structure_entropy_decomposition_determinant.lift_equiv (S i)) = step_function_structure_entropy_decomposition_determinant.lift_equiv (U.cls S) :=
  U.ultralimit_unique (ultrafilter_limit_structure.limit_structure.lift_equiv U S)
theorem constant_seq_converges (c : ℝ) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => (step_function_structure_entropy_decomposition_determinant.const c : step_function_structure_entropy_decomposition_determinant (L i))) ∧
    U.ultralimit (fun _ => step_function_structure_entropy_decomposition_determinant.const c) = step_function_structure_entropy_decomposition_determinant.const c :=
  U.ultralimit_unique (ultrafilter_limit_structure.limit_structure.const U c)
theorem lim_apply_operator (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (A : ℝ≥0) :
    U.ultralimit (fun i => (x i).is_rat_trunc A) = (U.ultralimit x).is_rat_trunc A :=
  (U.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).is_rat_trunc A)).2
theorem ultrafilter_limit_map_commute {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N']
    (U' : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L' N') (f : ∀ i, L i →o L' i) (boolean_component_weight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    step_function_structure_entropy_decomposition_determinant.map_step_function F hV hT (U.ultralimit x) = U'.ultralimit fun i => step_function_structure_entropy_decomposition_determinant.map_step_function (f i) (boolean_component_weight i) (ht i) (x i) :=
  (U'.ultralimit_unique ((U.ultralimit_satisfies_convergence hx).map_step_function U' f boolean_component_weight ht F hV hT hF)).2.symm
theorem ultrafilter_limit_map_single_source {L₀ : Type*} [valued_complete_lattice L₀] (f : ∀ i, L₀ →o L i) (boolean_component_weight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : step_function_structure_entropy_decomposition_determinant L₀) :
    step_function_structure_entropy_decomposition_determinant.map_step_function F hV hT z = U.ultralimit fun i => step_function_structure_entropy_decomposition_determinant.map_step_function (f i) (boolean_component_weight i) (ht i) z :=
  (U.ultralimit_unique (ultrafilter_limit_structure.limit_structure.of_injective_map f boolean_component_weight ht F hV hT hF z)).2.symm
theorem existence_of_optimal_path (C : ℝ) (_h : ∀ i, lift_sum_formula (L i) ≤ C) : ∃ lim : (∀ i, step_function_structure_entropy_decomposition_determinant (L i)) → step_function_structure_entropy_decomposition_determinant N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).is_rat_trunc A) ≤ ε ∧ dist (y i) ((y i).is_rat_trunc A) ≤ ε) →
      fin_sum_inclusion (lim x) (lim y) = ultrafilter_limit_ennreal 𝒰 (fun i => fin_sum_inclusion (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.ultralimit, fun x y h => ?_⟩
  have hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(ultrafilter_limit_respects_almost_le (U.binary_op_continuous hx hy)).symm, (U.lim_add_x hx hy).2, U.ultralimit_step_eq hx⟩
end valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
