module

public import Proofs.lattice_eval_orthogonal
import Proofs.antitone_valuation_integral
import Proofs.step_integral_semicontinuous
import Proofs.convex_projection_geometry_2
import Proofs.pi_lp2_metric_midpoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
def quadratic_form_optimality_structure (deg : L → EReal) (h : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  (∀ S, deg S ≤ (fin_sum_inclusion (lift_equiv S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (fin_sum_inclusion (lift_equiv (h.step a)) h : ℝ)
structure valuation_class_orthogonal_pair_lattice_steps (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem converges_const_imp_le {deg : L → EReal}
    (projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, valued_lattice.D1_lt_d S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (projection_image_open_perturbation T r hr1)
  obtain ⟨S, hS, total_coeff_degree⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast norm_inv_two_real_le_one)))
  have : c - min δ (c - r) < r := mod_cast total_coeff_degree.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem valuation_class_orthogonal_pair_lattice_steps.valuation_nontrivial_sublattice {deg : L → EReal} (hd : valuation_class_orthogonal_pair_lattice_steps deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem valuation_class_orthogonal_pair_lattice_steps.valuation_bounded_step_existence {deg : L → EReal} (hd : valuation_class_orthogonal_pair_lattice_steps deg) (B : ℝ)
    (hB : ∀ x : step_function_structure_entropy_decomposition_determinant L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → degree_integral_orthogonal_pair_lattice_steps (fun S => (deg S).toReal) x ≤ B * p_adic_norm_formula x) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, quadratic_form_optimality_structure deg h ∧ p_adic_norm_formula h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.valuation_nontrivial_sublattice
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : step_function_structure_entropy_decomposition_determinant L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      degree_integral_orthogonal_pair_lattice_steps d y ≤ B * p_adic_norm_formula y := fun y hy h_y_exists_6 => hB y hy fun a => (hP _).1 (h_y_exists_6 a)
  have hR : step_integral_minimizer.good_sublattice_structure P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      projection_image_open_perturbation := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := converges_const_imp_le hd.projection_image_open_perturbation fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(lift_sum_formula L), fun S hS =>
        (step_integral_minimizer.sqrt_bound_for_P h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, valued_complete_lattice.val_le_diameter S]⟩ }
  obtain ⟨h, hle, reduce_polynomial_identity_to_S, hn⟩ := hR.existence_of_optimal_path hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (reduce_polynomial_identity_to_S a).1, (reduce_polynomial_identity_to_S a).2]

private theorem finset_sum_real_to_ereal_orthogonal_pair_lattice_steps {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem valuation_bounded_step_existence (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L), Antitone S →
      (∀ z, fin_sum_inclusion z x = ∑ i, w i * fin_sum_inclusion z (lift_equiv (S i)) - c * z.step_mean) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * p_adic_norm_formula x : ℝ)) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, quadratic_form_optimality_structure deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have k_nonneg : d ⊥ = 0 := by simp [d, h0]
  refine (valuation_class_orthogonal_pair_lattice_steps.valuation_bounded_step_existence ⟨h0, h1, hT, sup, projection_image_open_perturbation⟩ B fun x hx kernel_nonzero => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := finite_step_strictly_monic_decomposition hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → degree_integral_orthogonal_pair_lattice_steps f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [step_integral_minimizer.step_integral_formula_step_integral_minimizer hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have total_coeff_degree : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [hermitian_trace_form_symmetric z x, eval_as_sup_over_principal_ideals x z, key (fun T => fin_sum_inclusion (lift_equiv T) z) (step_integral_minimizer.bottom_valuation_zero z)]
    rw [eval_top_equals_norm]
    simp only [hermitian_trace_form_symmetric (lift_equiv _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← finset_sum_real_to_ereal_orthogonal_pair_lattice_steps, EReal.coe_mul, ← total_coeff_degree ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← total_coeff_degree _ (kernel_nonzero _)]
  rw [key d k_nonneg]
  exact_mod_cast e ▸ hchain

def codimension_irreducible_component_dimension_3 (deg : L → EReal) (h x : step_function_structure_entropy_decomposition_determinant L) : ℝ≥0∞ :=
  ∫⁻ a, (((fin_sum_inclusion (lift_equiv (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg truncation_totalDegree_bound : L → EReal} {h h' : step_function_structure_entropy_decomposition_determinant L}

private theorem step_fine_approximation (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, valued_lattice.D1_lt_d (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ valued_complete_lattice.monotone_val_tendsto_iSup hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [valued_lattice.dist_of_le le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem step_function_continuity (x : step_function_structure_entropy_decomposition_determinant L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, valued_lattice.D1_lt_d S T < δ → |fin_sum_inclusion (lift_equiv S) x - fin_sum_inclusion (lift_equiv T) x| < ε := by
  have hn : 0 ≤ p_adic_norm_formula x := dist_nonneg
  refine ⟨(ε / (p_adic_norm_formula x + 1)) ^ 2, by positivity, fun S hS => (lipschitz_bound_dual_step_coupling_integrals S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (valued_lattice.D1_lt_d S T)]

theorem quadratic_form_optimality_structure.eq_integral_step (H : quadratic_form_optimality_structure deg h)
    (projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.step_mean : ℝ) := by
  rw [← eval_top_equals_norm h]
  refine le_antisymm (H.1 ⊤) (converges_const_imp_le projection_image_open_perturbation fun ε hε => ?_)
  obtain ⟨δ, hδ, box_extension_bound⟩ := step_function_continuity h ⊤ hε
  obtain ⟨a, ha⟩ := step_fine_approximation h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (box_extension_bound _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show fin_sum_inclusion (lift_equiv ⊤) h - ε < fin_sum_inclusion (lift_equiv (h.step a)) h by linarith)

private theorem ennreal_sub_toENNReal_le_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem quadratic_form_optimality_structure.exists_finite_step_approximation_orthogonal_pair_lattice_steps_2 (hd : valuation_class_orthogonal_pair_lattice_steps deg) (H : quadratic_form_optimality_structure deg h) :
    step_integral_minimizer.lower_semicontinuous_envelope fun S => (((fin_sum_inclusion (lift_equiv S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [step_integral_minimizer.bottom_valuation_zero, hd.bot]; simp
  top := by rw [eval_top_equals_norm, H.eq_integral_step hd.projection_image_open_perturbation, ← EReal.coe_sub, sub_self]; simp
  rank_lower_semi_continuous := by
    let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((fin_sum_inclusion (lift_equiv S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((fin_sum_inclusion (lift_equiv S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using ennreal_sub_toENNReal_le_iff (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine converges_const_imp_le hd.projection_image_open_perturbation fun ε hε => ?_
    obtain ⟨δ, hδ, box_extension_bound⟩ := step_function_continuity h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : valued_lattice.D1_lt_d S T < min ε δ := by rwa [valued_lattice.dist_comm_modular_lattice_metric_3]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (box_extension_bound S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show fin_sum_inclusion (lift_equiv T) h - y.toReal - ε < fin_sum_inclusion (lift_equiv S) h - y.toReal by linarith)

theorem quadratic_form_optimality_structure.degree_integral_lower_semicontinuous (hd : valuation_class_orthogonal_pair_lattice_steps deg) (H : quadratic_form_optimality_structure deg h) : LowerSemicontinuous (codimension_irreducible_component_dimension_3 deg h) :=
  (H.exists_finite_step_approximation_orthogonal_pair_lattice_steps_2 hd).epsilon_induced_lower_semicontinuous
theorem quadratic_form_optimality_structure.exists_finite_step_approx_within_eps (hd : valuation_class_orthogonal_pair_lattice_steps deg) (H : quadratic_form_optimality_structure deg h) (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : step_function_structure_entropy_decomposition_determinant L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ codimension_irreducible_component_dimension_3 deg h y ≤ codimension_irreducible_component_dimension_3 deg h x :=
  (H.exists_finite_step_approximation_orthogonal_pair_lattice_steps_2 hd).step_approximation_dense x hε
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
