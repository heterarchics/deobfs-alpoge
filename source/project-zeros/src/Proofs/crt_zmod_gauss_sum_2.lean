module

public import Proofs.diophantine_approximation_stability
public import Proofs.witt_vector_filtration_repr


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace frame_kappa_formula
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def crt_combine_zmod_crt_combination_and_module_maps (a q : ℕ) {b : ℕ} (e : vec_mod_q D a) (h : vec_mod_q D b) : vec_mod_q D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def reduce_zmod (q : ℕ) {s : ℕ} (w : vec_mod_q D s) : vec_mod_q D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem val_sum_bounded_by_top {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem crt_combine_val_eq {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : vec_mod_q D a) (h : vec_mod_q D b) (k : D) :
    (crt_combine_zmod_crt_combination_and_module_maps (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold crt_combine_zmod_crt_combination_and_module_maps
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact val_sum_bounded_by_top (ZMod.val_lt _) (ZMod.val_lt _)

theorem crt_combine_injective_crt_combination_and_module_maps {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : vec_mod_q D a × vec_mod_q D b => crt_combine_zmod_crt_combination_and_module_maps (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ q_exists
  have boolean_component_weight : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← crt_combine_val_eq hab, ← crt_combine_val_eq hab]
    exact congrArg (fun f => (f k).val) q_exists
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (boolean_component_weight k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (boolean_component_weight k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def crt_equiv_crt_combination_and_module_maps {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : vec_mod_q D a × vec_mod_q D b ≃ vec_mod_q D q :=
  Equiv.ofBijective (fun p => crt_combine_zmod_crt_combination_and_module_maps a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨crt_combine_injective_crt_combination_and_module_maps hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem crt_basis_coord_additive (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : vec_mod_q D a) (h : vec_mod_q D b) : additive_combinatorics_sieve.Field.lift_vec_to_O bs (crt_combine_zmod_crt_combination_and_module_maps a q e h) = additive_combinatorics_sieve.Field.lift_vec_to_O bs e + (a : O) * additive_combinatorics_sieve.Field.lift_vec_to_O bs h := by
  simp only [additive_combinatorics_sieve.Field.lift_vec_to_O, crt_combine_val_eq hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def crt_project_to_divisor (haq : a ∣ q) (over_preserves_membership : a ∣ s) (d : vec_mod_q D q) (w : vec_mod_q D s) : vec_mod_q D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom over_preserves_membership (ZMod a) (w k)

theorem cast_hom_eq_val_cast {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def crt_product_add_hom (haq : a ∣ q) (over_preserves_membership : a ∣ s) :
    (vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) →+ (vec_mod_q D a × vec_mod_q D b × vec_mod_q D b × (Unit → vec_mod_q D q)) :=
  AddMonoidHom.mk' (fun x => (crt_project_to_divisor haq over_preserves_membership x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [crt_project_to_divisor, map_add] <;> abel)

theorem surjective_pair_projection (haq : a ∣ q) (over_preserves_membership : a ∣ s) : Function.Surjective (crt_product_add_hom (D := D) (b := b) haq over_preserves_membership) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective over_preserves_membership (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (crt_project_to_divisor haq over_preserves_membership (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [crt_project_to_divisor]
  rw [Classical.choose_spec (ZMod.castHom_surjective over_preserves_membership (e k - ZMod.castHom haq _ (d () k)))]
  abel

def product_additive_hom_construction (haq : a ∣ q) (over_preserves_membership : a ∣ s) (π : vec_mod_q D b × vec_mod_q D b →+ vec_mod_q D b) :
    (vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) →+ (vec_mod_q D s × vec_mod_q D a × vec_mod_q D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, crt_project_to_divisor haq over_preserves_membership x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [crt_project_to_divisor, map_add] <;> abel)

theorem surjective_product_hom_from_pi (haq : a ∣ q) (over_preserves_membership : a ∣ s) (π : vec_mod_q D b × vec_mod_q D b →+ vec_mod_q D b)
    (hπ : Function.Surjective π) : Function.Surjective (product_additive_hom_construction (D := D) haq over_preserves_membership π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom over_preserves_membership _ (w k))), w, hh), ?_⟩
  show (w, crt_project_to_divisor haq over_preserves_membership _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [crt_project_to_divisor]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom over_preserves_membership _ (w k)))]
  abel

def swap_first_second_components : (vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) →+ (vec_mod_q D s × vec_mod_q D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem swap_components_surjective : Function.Surjective (swap_first_second_components (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def extract_a_component_from_tuple (haq : a ∣ q) (over_preserves_membership : a ∣ s) (U : product_finite_type → vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) : product_finite_type → vec_mod_q D a :=
  fun ω => crt_project_to_divisor haq over_preserves_membership (U ω).1 (U ω).2.1

def lift_to_q_module_via_pi (haq : a ∣ q) (over_preserves_membership : a ∣ s) (π : vec_mod_q D b × vec_mod_q D b →+ vec_mod_q D b)
    (U : product_finite_type → vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) : product_finite_type → vec_mod_q D q :=
  fun ω => crt_combine_zmod_crt_combination_and_module_maps a q (extract_a_component_from_tuple haq over_preserves_membership U ω) (π (U ω).2.2)

def corrected_q_module_map (haq : a ∣ q) (over_preserves_membership : a ∣ s) (π : vec_mod_q D b × vec_mod_q D b →+ vec_mod_q D b)
    (U : product_finite_type → vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b) : product_finite_type → vec_mod_q D q :=
  fun ω => lift_to_q_module_via_pi haq over_preserves_membership π U ω - reduce_zmod q (U ω).2.1

theorem main_estimate_with_basis (bs : Module.Basis D ℤ O) (haq : a ∣ q) (over_preserves_membership : a ∣ s) (hab : a * b = q)
    {U : product_finite_type → vec_mod_q D q × vec_mod_q D s × vec_mod_q D b × vec_mod_q D b} (hU : uniform_random_variable U)
    (π : vec_mod_q D b × vec_mod_q D b →+ vec_mod_q D b) (hπ : Function.Surjective π) :
    uniform_random_variable (shifted_pair (fun ω => (U ω).2.1) (lift_to_q_module_via_pi haq over_preserves_membership π U)) ∧
    uniform_random_variable (shifted_pair (fun ω => (U ω).2.1) (corrected_q_module_map haq over_preserves_membership π U)) ∧
    (∀ ω, additive_combinatorics_sieve.Field.lift_vec_to_O bs (lift_to_q_module_via_pi haq over_preserves_membership π U ω) = additive_combinatorics_sieve.Field.lift_vec_to_O bs (extract_a_component_from_tuple haq over_preserves_membership U ω) + (a : O) * additive_combinatorics_sieve.Field.lift_vec_to_O bs (π (U ω).2.2)) ∧
    (∀ ω, basis_repr_to_zmod bs a (additive_combinatorics_sieve.Field.lift_vec_to_O bs (U ω).1) = basis_repr_to_zmod bs a (additive_combinatorics_sieve.Field.lift_vec_to_O bs (corrected_q_module_map haq over_preserves_membership π U ω))) ∧
    probability_x (fun ω => additive_combinatorics_sieve.Field.lift_vec_to_O bs (lift_to_q_module_via_pi haq over_preserves_membership π U ω) ≠ additive_combinatorics_sieve.Field.lift_vec_to_O bs (U ω).2.1 + 1 * additive_combinatorics_sieve.Field.lift_vec_to_O bs (corrected_q_module_map haq over_preserves_membership π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : uniform_random_variable (fun ω => ((U ω).2.1, extract_a_component_from_tuple haq over_preserves_membership U ω, π (U ω).2.2)) :=
    uniform_random_variable.comp hU (surjective_add_hom_is_measurable (product_additive_hom_construction haq over_preserves_membership π) (surjective_product_hom_from_pi haq over_preserves_membership π hπ))
  have hi : uniform_random_variable (shifted_pair (fun ω => (U ω).2.1) (lift_to_q_module_via_pi haq over_preserves_membership π U)) :=
    indep_equiv_map h0 ((Equiv.refl _).prodCongr (crt_equiv_crt_combination_and_module_maps hab))
  have hii : uniform_random_variable (shifted_pair (fun ω => (U ω).2.1) (corrected_q_module_map haq over_preserves_membership π U)) :=
    indep_equiv_map hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (reduce_zmod q w))
  refine ⟨hi, hii, fun ω => crt_basis_coord_additive bs hab _ _, fun ω => ?_, ?_⟩
  · rw [coeff_reduction_divisor, coeff_reduction_divisor]
    funext k
    rw [← cast_hom_eq_val_cast haq, ← cast_hom_eq_val_cast haq]
    have e1 : ZMod.castHom haq (ZMod a) (corrected_q_module_map haq over_preserves_membership π U ω k) =
        ZMod.castHom haq (ZMod a) (lift_to_q_module_via_pi haq over_preserves_membership π U ω k) - ZMod.castHom over_preserves_membership (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (lift_to_q_module_via_pi haq over_preserves_membership π U ω k - reduce_zmod q (U ω).2.1 k) = _
      rw [map_sub, cast_hom_eq_val_cast over_preserves_membership]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (lift_to_q_module_via_pi haq over_preserves_membership π U ω k) = extract_a_component_from_tuple haq over_preserves_membership U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((extract_a_component_from_tuple haq over_preserves_membership U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [extract_a_component_from_tuple, crt_project_to_divisor]
    abel
  · obtain ⟨-, h_dual_deriv_2, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hii
    have key := additive_combinatorics_sieve.Field.lift_carry_failure_bound bs h_dual_deriv_2 (t := fun ω => additive_combinatorics_sieve.Field.lift_vec_to_O bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (additive_combinatorics_sieve.Field.lift_vec_to_O bs) h))
      (B := s) (fun ω => norm_bound_by_q bs _)
    refine le_trans (le_of_eq ?_) key
    refine probability_congr fun ω => ?_
    have h_approx_cond_14 : add_basis_repr_to_zmod bs (corrected_q_module_map haq over_preserves_membership π U ω) (additive_combinatorics_sieve.Field.lift_vec_to_O bs (U ω).2.1) = lift_to_q_module_via_pi haq over_preserves_membership π U ω := by
      funext k
      simp only [add_basis_repr_to_zmod, coeff_reduction_divisor, Pi.add_apply, corrected_q_module_map, Pi.sub_apply, reduce_zmod, sub_add_cancel]
    rw [h_approx_cond_14, one_mul, add_comm (additive_combinatorics_sieve.Field.lift_vec_to_O bs (U ω).2.1)]

end frame_kappa_formula

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
theorem param_matrix : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.good_norm_condition m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : product_finite_type → vec_mod_q E.w.D E.top) (W : product_finite_type → vec_mod_q E.w.D (E.complement_power E.υ))
        (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H₁ H₂ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
        uniform_random_variable (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ uniform_random_variable A₁ ∧ uniform_random_variable A₂ ∧
        probability_x (fun ω => E.w.twisted_module_map 1 A₁ ω ≠ E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        probability_x (fun ω => E.w.twisted_module_map 1 A₂ ω ≠ E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        uniform_random_variable D ∧ uniform_random_variable (shifted_pair W D) ∧ uniform_random_variable (shifted_pair W D₁) ∧ uniform_random_variable (shifted_pair W D₂) ∧
        probability_x (fun ω => E.lift_to_power r D ω ≠ E.lift_to_power r D₁ ω) ≤ E.sc.τ / 8 ∧
        probability_x (fun ω => E.lift_to_power r D ω ≠ E.lift_to_power r D₂ ω) ≤ E.sc.τ / 8 ∧
        probability_x (fun ω => E.w.twisted_module_map 1 A₁ ω ≠ E.w.twisted_module_map 1 W ω + 1 * E.w.twisted_module_map 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        probability_x (fun ω => E.w.twisted_module_map 1 A₂ ω ≠ E.w.twisted_module_map 1 W ω + 1 * E.w.twisted_module_map 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.lower_bound_on_M
  have exp_nilpotent_intertiner : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [main_structure_spectral_character_approximation.Υ, main_structure_spectral_character_approximation.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have over_preserves_membership : E.P ^ r ∣ E.complement_power E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.complement_power r = E.top := by
    simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]
    rw [← pow_add]
    congr 1
    omega
  have complement_mul : E.complement_power E.υ * E.Υ = E.top := by
    simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors
    (vec_mod_q E.w.D E.top × vec_mod_q E.w.D (E.complement_power E.υ) × vec_mod_q E.w.D (E.complement_power r) × vec_mod_q E.w.D (E.complement_power r)) ∅
  obtain ⟨hA1, hD1, h_mid_3, h_ring_map_eval, hw1⟩ :=
    frame_kappa_formula.main_estimate_with_basis (E.w.basis_poly_term 1) haq over_preserves_membership hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, local_cont_diff_congruence_2, lift_decomp, h_forall_ideal_sheaf, exists_lift_with_decomposition⟩ :=
    frame_kappa_formula.main_estimate_with_basis (E.w.basis_poly_term 1) haq over_preserves_membership hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have h_intro_19 : uniform_random_variable (shifted_pair (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    uniform_random_variable.comp hU (surjective_add_hom_is_measurable frame_kappa_formula.swap_first_second_components frame_kappa_formula.swap_components_surjective)
  have hτ := E.sc.tau_positive_2
  obtain ⟨⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, h_beta_t_le_lo, -⟩, -⟩ := E.beta_T_bounds
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ analytic_approx hE.1) h_bound_122
  have h_product_ge_one : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ h_product_ge_one hE.1) h_beta_t_le_lo
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have h_moller : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have h_tau_fixed_2 : 1 ≤ E.sc.τ * E.g.β := by
    have beta_ne_zero : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right term_dkpmwk beta_ne_zero.le
    rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simpa [main_structure_spectral_character_approximation.Υ] using this
  have z_sub_x_ne_zero : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have h_lower_bound_42 : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.complement_power E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.complement_power E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.complement_power E.υ : ℕ) * (E.Υ : ℕ) := by rw [← complement_mul]; push_cast; ring
    have zero_character_bounded_denominator : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ zero_character_bounded_denominator, hq]
    nlinarith [mul_le_mul_of_nonneg_left z_sub_x_ne_zero hs0.le]
  refine ⟨fun ω => (U ω).1, frame_kappa_formula.corrected_q_module_map haq over_preserves_membership (AddMonoidHom.fst _ _) U,
    frame_kappa_formula.corrected_q_module_map haq over_preserves_membership (AddMonoidHom.snd _ _) U, frame_kappa_formula.lift_to_q_module_via_pi haq over_preserves_membership (AddMonoidHom.fst _ _) U,
    frame_kappa_formula.lift_to_q_module_via_pi haq over_preserves_membership (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, frame_kappa_formula.extract_a_component_from_tuple haq over_preserves_membership U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    uniform_random_variable.comp hU (surjective_add_hom_is_measurable (frame_kappa_formula.crt_product_add_hom haq over_preserves_membership) (frame_kappa_formula.surjective_pair_projection haq over_preserves_membership)),
    pair_independent_snd hA1, pair_independent_snd hA2, ?_, ?_, pair_independent_snd h_intro_19, h_intro_19, hD1, local_cont_diff_congruence_2, ?_, ?_,
    hw1.trans hbound, exists_lift_with_decomposition.trans hbound⟩
  · rw [probability_of_false_event fun ω h => h (h_mid_3 ω)]; positivity
  · rw [probability_of_false_event fun ω h => h (lift_decomp ω)]; positivity
  · rw [probability_of_false_event fun ω h => h (h_ring_map_eval ω)]; positivity
  · rw [probability_of_false_event fun ω h => h (h_forall_ideal_sheaf ω)]; positivity

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end
