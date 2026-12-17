import Mathlib
import Proofs.cocycle_fixed_point_data
import Proofs.analytic_matrix_derivatives
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem analytic_constant_implication_holds : analytic_constant_implication := by
  intro main_implies_analytic G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := main_implies_analytic G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem analytic_composition_preserves_smoothness {f : E → Matrix m n ℝ} {s : Set E} (hf : matrix_analytic_on ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : matrix_analytic_on ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem chain_rule_for_smooth_composition {f : E → Matrix m n ℝ} {s : Set E} (hf : matrix_analytic_on ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : matrix_fderiv ℝ (fun t => f (β t)) u w = matrix_fderiv ℝ f (β u) (fderiv ℂ β u w) ∧
      matrix_fderiv ℝ (fun t => f (β t)) u (I * w) = matrix_fderiv ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => matrix_chain_rule (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem linear_map_preserves_smoothness_and_derivatives [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : matrix_analytic_on ℝ f s) : matrix_analytic_on ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, matrix_fderiv ℝ (fun x => T (f x)) x w = T (matrix_fderiv ℝ f x w) :=
  ⟨fun i j x hx => analytic_comp_linear_map_analytic_matrix_operations ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact fderiv_linear_map_composition ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem projection_is_analytic {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
    (X : equivariant_projection S Γ g) {q : full_point G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : full_point G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : full_point G d e => q.2.1) (X.analytic q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem main_implication_chain_holds_good_uniformization_hypotheses : main_implication_chain_good_uniformization_hypotheses_2 := by
  intro u1 _ h_main_implication local_diffeo_consequences pair_four_eq_neg_2 mk_derivative_from_leibniz G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := local_diffeo_consequences p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have aeval_eq_scaled : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have exists_integer_valued_element_sharing_kernel : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (aeval_eq_scaled b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (matrix_over g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.to_matrix_map)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 aeval_eq_scaled)
      (pair_four_eq_neg_2 G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : matrix_analytic_on ℝ (fun v => generic_lower_right_block R.Hp (upper_to_real_block v)) (transcendence_flatness_framework g) := fun i j v boolean_component_weight =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : topologically_generates g × topologically_generates g) => upper_to_real_block v x.1 x.2)
      (fun x => (h_main_implication g).2.1 x.1 x.2 v boolean_component_weight) (R.Hp i j)
  let M : upper_triangle_function g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * generic_lower_right_block R.Hp (upper_to_real_block v)
  let Ψ : upper_triangle_function g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨matrix_M_is_positive, h_rescaled_deriv⟩ := linear_map_preserves_smoothness_and_derivatives (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, cone_membership_divisibility⟩ := linear_map_preserves_smoothness_and_derivatives (mulRightLinearMap (Fin r) ℝ B') (f := M) matrix_M_is_positive
  have hG : ∀ v ∈ transcendence_flatness_framework g, (M v * B').PosDef := fun v boolean_component_weight => (R.pos v boolean_component_weight).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ transcendence_flatness_framework g, IsUnit (M v * B').det := fun v boolean_component_weight => (hG v boolean_component_weight).det_pos.ne'.isUnit
  have psi_analytic : matrix_analytic_on ℝ Ψ (transcendence_flatness_framework g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v boolean_component_weight => (hu v boolean_component_weight).ne_zero) matrix_M_is_positive).1
  have h_fderiv_zero : ∀ v ∈ transcendence_flatness_framework g, ∀ w, matrix_fderiv ℝ upper_to_real_block v (I • w) ∈ L → matrix_fderiv ℝ Ψ v w = 0 := by
    rintro v boolean_component_weight w ⟨C, hC'⟩
    have ev := (h_main_implication g).1.mem_nhds boolean_component_weight
    have h1 : matrix_fderiv ℝ M v w = Cᵀ * M v := by
      have h2 : (matrix_fderiv ℝ (fun v => generic_lower_right_block R.Hp (upper_to_real_block v)) v w)ᵀ = matrix_fderiv ℝ (fun v => generic_lower_right_block R.Hp (upper_to_real_block v)) v w :=
        fderiv_congr_eventuallyEq (f := fun v => (generic_lower_right_block R.Hp (upper_to_real_block v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.to_matrix_map (matrix_fderiv ℝ upper_to_real_block v (I • w)) * B' := hC'
      refine (h_rescaled_deriv v boolean_component_weight w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.shift_deriv v boolean_component_weight, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (generic_lower_right_block R.Hp (upper_to_real_block v))ᵀ = _ from (R.pos v boolean_component_weight).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ transcendence_flatness_framework g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG psi_analytic).2 v boolean_component_weight w
    rw [fderiv_congr_eventuallyEq (f' := M) (Filter.mem_of_superset ev h4), show matrix_fderiv ℝ (fun v => M v * B') v w = _ from cone_membership_divisibility v boolean_component_weight w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v boolean_component_weight, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (matrix_fderiv ℝ Ψ v w) (hu v boolean_component_weight), h5, Matrix.mul_zero]
  obtain ⟨q0, zero_character_bounded_denominator⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine mk_derivative_from_leibniz G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => analytic_composition_preserves_smoothness psi_analytic (projection_is_analytic X hq) (X.analytic q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 zero_character_bounded_denominator q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (projection_is_analytic X h0) hβ
    have h1 := derivative_in_submodule_locally L (fun i j => (analytic_composition_preserves_smoothness (h_main_implication g).2.1 hτ (X.analytic _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(chain_rule_for_smooth_composition (h_main_implication g).2.1 hτ (X.analytic _ h0).2 1).2] at h1
    exact congrFun (congrFun ((chain_rule_for_smooth_composition psi_analytic hτ (X.analytic _ h0).2 1).1.trans (h_fderiv_zero _ (X.analytic _ h0).2 _ h1)) i) j
  have theta_in_nonunits : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.analytic _ zero_character_bounded_denominator).2)
  have hsy : ∀ q ∈ S, (generic_lower_right_block R.Hp (upper_to_real_block (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (generic_lower_right_block R.Hp (upper_to_real_block (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.analytic q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.analytic q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at theta_in_nonunits hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, theta_in_nonunits, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (int_to_real_matrix_map (R.ρ (X.π γ)) * (B' * ψ)) = int_to_real_matrix_map (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (int_to_real_matrix_map _), show int_to_real_matrix_map (R.ρ (X.π γ)) * B' = B' * int_to_real_matrix_map C from h2, Matrix.mul_assoc B' (int_to_real_matrix_map C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [exists_integer_valued_element_sharing_kernel]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, theta_in_nonunits, Matrix.mul_one]
  · have h1 := (hsy q0 zero_character_bounded_denominator).eq
    have h2 := (hsy _ (hc.u_range_countable γ.1 γ.2 q0 zero_character_bounded_denominator)).eq
    have h3 := R.pos _ (X.analytic _ (hc.u_range_countable γ.1 γ.2 q0 zero_character_bounded_denominator)).2
    have h4 : (int_to_real_matrix_map _)ᵀ * _ * int_to_real_matrix_map _ = _ := R.inv (X.π γ) _ (X.analytic _ zero_character_bounded_denominator).2
    have h5 : int_to_real_matrix_map (R.ρ (X.π γ)) * int_to_real_matrix_map (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have reduction_coordinate_height_dichotomy := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have z_sub_x_ne_zero := hfix _ ψ
    rw [← X.r_equivariance_under_sl2z γ q0 zero_character_bounded_denominator] at h4
    rw [transpose_mul, show (generic_lower_right_block R.Hp _)ᵀ = _ from (R.pos _ (X.analytic _ zero_character_bounded_denominator).2).1.eq] at h1
    rw [transpose_mul, show (generic_lower_right_block R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [fiber_action_on_point] at h2 ⊢
    generalize B' * ψ = P, int_to_real_matrix_map (R.ρ (X.π γ)) = ρ, int_to_real_matrix_map (R.ρ (X.π γ⁻¹)) = σ, generic_lower_right_block R.Hp (upper_to_real_block (X.pr q0.2.1)) = H,
      generic_lower_right_block R.Hp (upper_to_real_block (X.pr (extend_action γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at reduction_coordinate_height_dichotomy h7
    have h_sub_ne_zero : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, reduction_coordinate_height_dichotomy, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, h_sub_ne_zero]
    simp only [Matrix.mul_assoc, z_sub_x_ne_zero]

def matrix_to_flat_linear_equiv (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_diagonal_mul_equals_flat_mul {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrix_to_flat_linear_equiv R m n x = matrix_to_flat_linear_equiv R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem second_main_implication_chain_holds : main_implication_chain_2_good_uniformization_hypotheses_2 := by
  intro boolean_component_weight ht at_5 G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, minimum_exponential_sum_implies_zero_derivative⟩, -⟩ := boolean_component_weight g
  obtain ⟨Z, integer_matrix_one, -, power_p_minus_one_in_closure⟩ := (ht g _ (Fin r) R).2
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => coord_is_special k γ :=
    fun k _ γ => by rw [integer_matrix_one, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := at_5 G d e h S Γ hc hconn g X.toequivariant_projection _ Z (K.map (matrix_to_flat_linear_equiv ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact (block_diagonal_mul_equals_flat_mul _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrix_to_flat_linear_equiv ℝ _ _ x = matrix_to_flat_linear_equiv ℝ _ _ x ↔ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, extend_scalars_submodule_theta_series_lie_algebra, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrix_to_flat_linear_equiv ℝ _ _).toLinearMap) (matrix_to_flat_linear_equiv ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : matrix_over g ℝ) (x y : is_product_function g r ℝ),
      trace_quadratic_form_good_uniformization_hypotheses H x y = matrix_to_flat_linear_equiv ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrix_to_flat_linear_equiv ℝ _ _ y := fun H x y => by
    rw [block_diagonal_mul_equals_flat_mul, trace_quadratic_form_good_uniformization_hypotheses, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrix_to_flat_linear_equiv ℝ (topologically_generates g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrix_to_flat_linear_equiv ℝ (topologically_generates g) (Fin r)).toLinearMap
  have hT : ∀ x, matrix_to_flat_linear_equiv ℝ _ _ (T x) = P *ᵥ matrix_to_flat_linear_equiv ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrix_to_flat_linear_equiv ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrix_to_flat_linear_equiv ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← block_diagonal_mul_equals_flat_mul, ← block_diagonal_mul_equals_flat_mul, hT, mulVec_mulVec, mulVec_mulVec, ← one_point_weighted_sum_probabilistic_independence_bounds]
    exact congrArg (· *ᵥ _) (pow_four_le_two_pow γ)
  · have h1 := (two_pow_le_ack_three p hp).eq
    rw [transpose_mul, show (generic_lower_right_block Z.Hp _)ᵀ = _ from (Z.pos _ (X.analytic p hp).2).1.eq, power_p_minus_one_in_closure, minimum_exponential_sum_implies_zero_derivative] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end theta_series_lie_algebra.good_uniformization_hypotheses
