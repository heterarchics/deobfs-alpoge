import Mathlib
import Proofs.representation_invariant_mean
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open Kronecker
variable {g : ℕ} {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem eval_fromBlocks_decomposition (H : p → p → MvPolynomial (topologically_generates g × topologically_generates g) ℝ) (H' : q → q → MvPolynomial (topologically_generates g × topologically_generates g) ℝ) (A : matrix_over g ℝ) :
    generic_lower_right_block (fun i j => fromBlocks (of H) 0 0 (of H') i j) A = fromBlocks (generic_lower_right_block H A) 0 0 (generic_lower_right_block H' A) := by
  ext (i | i) (j | j) <;> simp [generic_lower_right_block]

def bound_sum_fintype (R : positive_definite_rep_data g p) (R' : positive_definite_rep_data g q) : positive_definite_rep_data g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  to_matrix_map := ⟨⟨fun a => fromBlocks (R.to_matrix_map a) 0 0 (R'.to_matrix_map a), fun a b => by simp [fromBlocks_add]⟩,
    fun c a => by simp [fromBlocks_smul]⟩
  Hp := fun i j => fromBlocks (of R.Hp) 0 0 (of R'.Hp) i j
  pos := fun v boolean_component_weight => by
    have h1 := R.pos v boolean_component_weight
    have h2 := R'.pos v boolean_component_weight
    rw [eval_fromBlocks_decomposition]
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _)
  inv := fun γ v boolean_component_weight => by
    simp [eval_fromBlocks_decomposition, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, R.inv γ v boolean_component_weight, R'.inv γ v boolean_component_weight]
  shift_deriv := fun v boolean_component_weight w => by
    simp only [eval_fromBlocks_decomposition, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← R.shift_deriv v boolean_component_weight w, ← R'.shift_deriv v boolean_component_weight w]
    ext (i | i) (j | j) <;> simp [matrix_fderiv]

theorem eval_kronecker_product (H : p → p → MvPolynomial (topologically_generates g × topologically_generates g) ℝ) (H' : q → q → MvPolynomial (topologically_generates g × topologically_generates g) ℝ) (A : matrix_over g ℝ) :
    generic_lower_right_block (fun i j : p × q => H i.1 j.1 * H' i.2 j.2) A = generic_lower_right_block H A ⊗ₖ generic_lower_right_block H' A := by
  ext i j
  simp [generic_lower_right_block]

def posDef_kronecker_product (h_main_implication : strip_domain_existence) (R : positive_definite_rep_data g p) (R' : positive_definite_rep_data g q) : positive_definite_rep_data g (p × q) where
  ρ := ⟨⟨fun γ => R.ρ γ ⊗ₖ R'.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩
  to_matrix_map := ⟨⟨fun a => R.to_matrix_map a ⊗ₖ (1 : Matrix q q ℝ) + (1 : Matrix p p ℝ) ⊗ₖ R'.to_matrix_map a, fun a b => by
    simp only [map_add, add_kronecker, kronecker_add]; abel⟩, fun c a => by
    simp only [map_smul, smul_kronecker, kronecker_smul, smul_add, RingHom.id_apply]⟩
  Hp := fun i j => R.Hp i.1 j.1 * R'.Hp i.2 j.2
  pos := fun v boolean_component_weight => by rw [eval_kronecker_product]; exact (R.pos v boolean_component_weight).kronecker (R'.pos v boolean_component_weight)
  inv := fun γ v boolean_component_weight => by
    have : (R.ρ γ ⊗ₖ R'.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R'.ρ γ).map Int.cast := by
      ext i j
      simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, eval_kronecker_product, this]
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, R.inv γ v boolean_component_weight, R'.inv γ v boolean_component_weight]
  shift_deriv := fun v boolean_component_weight w => by
    have hd : ∀ P : MvPolynomial (topologically_generates g × topologically_generates g) ℝ,
        DifferentiableAt ℝ (fun y => MvPolynomial.eval (fun e : topologically_generates g × topologically_generates g => upper_to_real_block y e.1 e.2) P) v := fun P =>
      (AnalyticAt.aeval_mvPolynomial (fun e : topologically_generates g × topologically_generates g => (h_main_implication g).2.1 e.1 e.2 v boolean_component_weight) P).differentiableAt
    simp only [eval_kronecker_product, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one,
      ← R.shift_deriv v boolean_component_weight w, ← R'.shift_deriv v boolean_component_weight w]
    ext i j
    simp only [matrix_fderiv, of_apply, kroneckerMap_apply, Matrix.add_apply, generic_lower_right_block]
    rw [fderiv_fun_mul (hd _) (hd _)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem eval_identity_matrix (A : matrix_over g ℝ) : generic_lower_right_block (fun i j : q => (1 : Matrix q q (MvPolynomial (topologically_generates g × topologically_generates g) ℝ)) i j) A = 1 := by
  ext i j
  simp only [generic_lower_right_block, of_apply, one_apply]
  split_ifs <;> simp

def posDef_trivial_identity (g : ℕ) (q : Type) [Fintype q] [DecidableEq q] : positive_definite_rep_data g q where
  ρ := 1
  to_matrix_map := 0
  Hp := fun i j => (1 : Matrix q q _) i j
  pos := fun v _ => eval_identity_matrix (q := q) (upper_to_real_block v) ▸ PosDef.one
  inv := fun γ v _ => by simp [eval_identity_matrix]
  shift_deriv := fun v _ w => by
    ext i j
    simp [eval_identity_matrix, matrix_fderiv]

theorem galois_descent_final_combination : main_conjecture_chain_4 := fun h_main_implication g _ q _ _ _ _ R =>
  ⟨fun R' => ⟨⟨bound_sum_fintype R R', fun _ => rfl, fun _ => rfl⟩, posDef_kronecker_product h_main_implication R R', fun _ => rfl⟩, posDef_kronecker_product h_main_implication R (posDef_trivial_identity g q),
    fun _ => kronecker_one _, fun a => by
      show R.to_matrix_map a ⊗ₖ (1 : Matrix q q ℝ) + 1 ⊗ₖ (0 : Matrix q q ℝ) = _
      rw [kronecker_zero, add_zero, kronecker_one], fun A => by
      refine (eval_kronecker_product _ _ A).trans ?_
      rw [show generic_lower_right_block (posDef_trivial_identity g q).Hp A = 1 from eval_identity_matrix A, kronecker_one]⟩

theorem decomposition_implication_good_uniformization_hypotheses_3 : decomposition_implication_good_uniformization_hypotheses_2 := by
  intro boolean_component_weight ht g Γ _ π 𝓕 hfin hsub
  obtain ⟨⟨V, hV, -⟩, bad_reduction_condition, h1, -⟩ := boolean_component_weight g
  let Ok : Set (Γ → ℚ) → Prop := fun 𝓕 => ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : positive_definite_rep_data g p),
    ∀ f ∈ 𝓕, ∃ a : p → p → ℚ, ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
  have h_product_bound_7 : ∀ A B, Ok A → Ok B → Ok (A ∪ B) := by
    rintro A B ⟨p, _, _, R, h⟩ ⟨q, _, _, R', h'⟩
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := ((ht g p q R).1 R').1
    refine ⟨_, _, _, Z, ?_⟩
    rintro f (hf | hf)
    · obtain ⟨a, ha⟩ := h f hf
      exact ⟨fun i j => fromBlocks (of a) 0 0 0 i j, fun γ => by simp [ha, one_point_weighted_sum_probabilistic_independence_bounds, Fintype.sum_sum_type]⟩
    · obtain ⟨a, ha⟩ := h' f hf
      exact ⟨fun i j => fromBlocks 0 0 0 (of a) i j, fun γ => by simp [ha, one_point_weighted_sum_probabilistic_independence_bounds, Fintype.sum_sum_type]⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ f ∈ coeff_existence_over_K π, Ok {f} := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      refine ⟨_, _, _, V, fun _ h => h ▸ ⟨fun i j => if i = y.1 then if j = y.2 then 1 else 0 else 0, fun γ => ?_⟩⟩
      rw [Finset.sum_eq_single y.1 (fun i _ hi => by simp [hi]) (by simp)]
      simp [hV]
    | algebraMap c => exact ⟨_, _, _, bad_reduction_condition, fun _ h => h ▸ ⟨fun _ _ => c, fun γ => by simp [h1]⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, _, _, R, h⟩ := h_product_bound_7 _ _ hx hy
      obtain ⟨a, ha⟩ := h x (Or.inl rfl)
      obtain ⟨b, hb⟩ := h y (Or.inr rfl)
      exact ⟨_, _, _, R, fun _ h => h ▸ ⟨a + b, fun γ => by
        simp only [Pi.add_apply, ha, hb, add_mul, Finset.sum_add_distrib]⟩⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, _, _, R, h⟩ := hx
      obtain ⟨q, _, _, R', h'⟩ := hy
      obtain ⟨a, ha⟩ := h x rfl
      obtain ⟨b, hb⟩ := h' y rfl
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := ((ht g p q R).1 R').2
      refine ⟨_, _, _, Z, fun _ h => h ▸ ⟨fun i j => a i.1 j.1 * b i.2 j.2, fun γ => ?_⟩⟩
      simp only [Pi.mul_apply, ha, hb, one_point_weighted_sum_probabilistic_independence_bounds, Fintype.sum_prod_type, kroneckerMap_apply, Int.cast_mul, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
  show Ok 𝓕
  induction 𝓕, hfin using Set.Finite.induction_on with
  | empty => exact ⟨_, _, _, bad_reduction_condition, fun _ h => h.elim⟩
  | insert _ _ ih => exact h_product_bound_7 _ _ (house_one_le_one_house_function_and_theta_polynomials _ (hsub (Set.mem_insert _ _))) (ih fun x hx => hsub (Set.mem_insert_of_mem _ hx))

theorem main_implication_chain_instance_good_uniformization_hypotheses : main_implication_chain_1_good_uniformization_hypotheses_3 := by
  intro ht rep at_5 G d e _ _ h S Γ hcov hconn g X 𝓕 hfin hsub
  obtain ⟨p, _, _, R, hR⟩ := rep g Γ X.π 𝓕 hfin hsub
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := (ht g p p R).2
  let ρ : (K : Type) → [CommRing K] → Γ →* Matrix p p K := fun K _ =>
    (Int.castRingHom K).mapMatrix.toMonoidHom.comp (R.ρ.comp X.π)
  have h_reindex : ∀ (K : Type) [CommRing K] γ (B : Matrix p p K),
      (Z.ρ (X.π γ)).map (Int.cast : ℤ → K) *ᵥ (fun x => B x.1 x.2) = fun x => (ρ K γ * B) x.1 x.2 := by
    intro K _ γ B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply, one_point_weighted_sum_probabilistic_independence_bounds]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blockDiagonal_apply, ρ]
  let K : Submodule ℚ (p × p → ℚ) := Submodule.span ℚ (Set.range fun γ x => (ρ ℚ γ - 1) x.1 x.2)
  have term_zufvih : ∀ γ, (fun x : p × p => (ρ ℚ γ - 1) x.1 x.2) ∈ K := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  obtain ⟨P, hP, hK, -, hc⟩ := at_5 G d e h S Γ hcov hconn g X _ Z K fun γ x hx => by
      refine Submodule.span_le (p := K.comap ((Z.ρ (X.π γ)).map (Int.cast : ℤ → ℚ)).mulVecLin) |>.2 ?_ hx
      rintro _ ⟨δ, rfl⟩
      show (Z.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ (fun x => (ρ ℚ δ - 1) x.1 x.2) ∈ K
      rw [h_reindex]
      convert K.sub_mem (term_zufvih (γ * δ)) (term_zufvih γ) using 1
      funext y
      simp only [Matrix.mul_sub, Matrix.mul_one, map_mul, Matrix.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
  have hcast : ∀ γ i j, (((ρ ℚ γ - 1) i j : ℚ) : ℝ) = (ρ ℝ γ - 1) i j := fun γ i j => by
    simp only [ρ, Matrix.sub_apply, one_apply]
    split_ifs <;> simp
  let ι : (p × p → ℚ) →ₗ[ℚ] (p × p → ℝ) := (Algebra.linearMap ℚ ℝ).compLeft _
  let A : Submodule ℝ (p × p → ℝ) := Submodule.span ℝ (Set.range fun γ x => (ρ ℝ γ - 1) x.1 x.2)
  obtain ⟨c, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.span_le (p := A) |>.2 (by
      rintro _ ⟨b, hb, rfl⟩
      refine Submodule.span_le (p := (A.restrictScalars ℚ).comap ι) |>.2 ?_ hb
      rintro _ ⟨γ, rfl⟩
      exact Submodule.subset_span ⟨γ, funext fun x => (hcast γ _ _).symm⟩)
    ((hK (P *ᵥ fun x => (1 : Matrix p p ℝ) x.1 x.2)).1 (by rw [mulVec_mulVec, hP])))
  have hE : ∀ γ, ∑ δ ∈ c.support, c δ • (ρ ℝ (γ * δ) - 1 - (ρ ℝ γ - 1) - (ρ ℝ δ - 1)) = ρ ℝ γ - 1 := fun γ => by
    have h1 : (P *ᵥ fun x => (1 : Matrix p p ℝ) x.1 x.2) = fun x => (∑ δ ∈ c.support, c δ • (ρ ℝ δ - 1)) x.1 x.2 := by
      rw [← hc1, Finsupp.sum]
      funext x
      simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply]
    have h2 := congrArg (· *ᵥ fun x => (1 : Matrix p p ℝ) x.1 x.2) (hc γ)
    have h3 := (hK fun x => (ρ ℝ γ - 1) x.1 x.2).2
      (Submodule.subset_span ⟨_, term_zufvih γ, funext fun x => hcast γ x.1 x.2⟩)
    simp only [← mulVec_mulVec, int_to_real_matrix_map, h1, h_reindex, Matrix.mul_one] at h2
    rw [show (fun x : p × p => (ρ ℝ γ - 1) x.1 x.2) = (fun x => ρ ℝ γ x.1 x.2) - fun x => (1 : Matrix p p ℝ) x.1 x.2
      from rfl, mulVec_sub, h2, h1] at h3
    have h4 : ρ ℝ γ * ∑ δ ∈ c.support, c δ • (ρ ℝ δ - 1) - ∑ δ ∈ c.support, c δ • (ρ ℝ δ - 1) = ρ ℝ γ - 1 := by
      ext i j
      exact congrFun h3 (i, j)
    refine Eq.trans ?_ h4
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Matrix.mul_smul, ← smul_sub, map_mul, Matrix.mul_sub, Matrix.mul_one, sub_sub_sub_cancel_right]
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have hρ : ∀ δ i j, ρ ℚ δ i j = (R.ρ (X.π δ) i j : ℚ) := fun _ _ _ => rfl
  generalize ρ ℚ = ρ₁ at hcast hρ
  generalize ρ ℝ = ρ₂ at hcast hE
  clear * - hcast hρ hE hl hR
  have l_ne_one : ∀ y : ℚ, l y = y := fun y => LinearMap.congr_fun hl y
  have linear_le_tower : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have h_k_exists_3 : ∀ γ, ∑ δ ∈ c.support, l (c δ) • (ρ₁ (γ * δ) - 1 - (ρ₁ γ - 1) - (ρ₁ δ - 1)) = ρ₁ γ - 1 := fun γ => by
    ext i j
    have := congrArg (fun A => l (A i j)) (hE γ)
    beta_reduce at this
    rw [← hcast, l_ne_one, Matrix.sum_apply, map_sum] at this
    rw [← this, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← linear_le_tower, Matrix.sub_apply _ (ρ₁ δ - 1),
      Matrix.sub_apply _ (ρ₁ γ - 1), Matrix.sub_apply _ (ρ₂ δ - 1), Matrix.sub_apply _ (ρ₂ γ - 1), Rat.cast_sub,
      Rat.cast_sub, hcast, hcast, hcast]
  let t : Γ →₀ ℚ := Finsupp.single 1 1 - ∑ δ ∈ c.support, l (c δ) • (Finsupp.single δ 1 - Finsupp.single 1 1)
  have ht' : ∀ f : Γ → ℚ, ∑ δ ∈ t.support, t δ * f δ = f 1 - ∑ δ ∈ c.support, l (c δ) * (f δ - f 1) := fun f => by
    show Finsupp.linearCombination ℚ f t = _
    simp only [t, map_sub, map_sum, map_smul, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  clear_value t
  refine ⟨t.support, t, by simpa using ht' 1, fun f hf γ => ?_⟩
  obtain ⟨a, ha⟩ := hR f hf
  let φ : Matrix p p ℚ →ₗ[ℚ] ℚ := ∑ i, ∑ j, a i j • entryLinearMap ℚ ℚ i j
  have hφ : ∀ δ, φ (ρ₁ δ) = f δ := fun δ => by simp [φ, ha, hρ]
  have h1 := congrArg φ (h_k_exists_3 γ)
  have h2 : φ 1 = f 1 := by rw [← hφ, map_one ρ₁]
  simp only [map_sum, map_smul, map_sub, hφ, h2, smul_eq_mul] at h1
  rw [ht' fun δ => f (γ * δ), ht', mul_one, sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib]
  exact h1.symm.trans (Finset.sum_congr rfl fun δ _ => by ring)

end theta_series_lie_algebra.good_uniformization_hypotheses
