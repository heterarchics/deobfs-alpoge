module

public import Proofs.spectral_approximation_main
public import Proofs.crt_lift_entropy_bounds
public import Proofs.crt_independence_lift
public import Proofs.outer_measure_properties
public import Proofs.independent_family_props
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.modular_reduction_crt_lift
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduce_mod_cast (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]

theorem reduce_one_well_defined (E : main_structure_spectral_character_approximation L) {q q' : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (X' : product_finite_type → vec_mod_q E.w.D q') (o : product_finite_type)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.twisted_module_map 1 X o = E.w.twisted_module_map 1 X' o := by
  simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, h]

theorem reduce_well_defined (E : main_structure_spectral_character_approximation L) (r : ℕ) {q q' : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (X' : product_finite_type → vec_mod_q E.w.D q')
    (o : product_finite_type) (h : ∀ j, (X o j).val = (X' o j).val) : E.lift_to_power r X o = E.lift_to_power r X' o := by
  funext j
  rw [reduce_mod_cast, reduce_mod_cast, h]

theorem preservation_under (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : product_finite_type → vec_mod_q E.w.D N) (H : product_finite_type → vec_mod_q E.w.D K) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (shifted_pair (E.lift_to_power r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let diff_times_count : vec_mod_q E.w.D N →+ vec_mod_q E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_g_d_bound : Function.Surjective diff_times_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : vec_mod_q E.w.D N × vec_mod_q E.w.D K →+ vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D K :=
    diff_times_count.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_g_d_bound y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := uniform_random_variable.comp h (surjective_add_hom_is_measurable f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.lift_to_power r Y o j = ZMod.cast (Y o j)
  rw [reduce_mod_cast, ZMod.cast_eq_val, Int.cast_natCast]

theorem P_pow_r_times_inverse_eq_top (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.complement_power r = E.top := by
  simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem preservation_pair (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : product_finite_type → vec_mod_q E.w.D N) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (E.lift_mod_n r Y H E.top) := by
  have hp := preservation_under E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.complement_power r = N' →
      uniform_random_variable (fun o (j : E.w.D) => ((((E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r Y) H hp).1
  exact key E.top (P_pow_r_times_inverse_eq_top E hr)

theorem reduce_of_pairing_roundtrip (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : product_finite_type → vec_mod_q E.w.D N) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (o : product_finite_type) :
    E.lift_to_power r (E.lift_mod_n r Y H E.top) o = E.lift_to_power r Y o := by
  funext j
  have htop := P_pow_r_times_inverse_eq_top E hr
  have hlt : (E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.lift_to_power r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.complement_power r := Nat.mul_le_mul_left _ h2
  rw [reduce_mod_cast]
  simp only [main_structure_spectral_character_approximation.lift_mod_n]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def min_add_x (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem crt_combine_val {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (min_add_x Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem zmod_crt_lift_injective {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (min_add_x Ω M) := by
  intro x y h
  have boolean_component_weight := congrArg ZMod.val h
  rw [crt_combine_val, crt_combine_val] at boolean_component_weight
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) boolean_component_weight
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have sym_implies : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at boolean_component_weight
    exact Nat.eq_of_mul_eq_mul_left sym_implies (Nat.add_left_cancel boolean_component_weight)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def equiv_fun_prod_to_fun_mul (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    vec_mod_q D Ω × vec_mod_q D M ≃ vec_mod_q D (Ω * M) :=
  Equiv.ofBijective (fun x j => min_add_x Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => zmod_crt_lift_injective (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem reduce_lift_fst (E : main_structure_spectral_character_approximation L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : product_finite_type → vec_mod_q E.w.D Ω) (V : product_finite_type → vec_mod_q E.w.D M) (o : product_finite_type) :
    E.lift_to_power r (crt_lift_preservation_and_bounds.lift X V) o = E.lift_to_power r X o := by
  funext j
  have boolean_component_weight : (crt_lift_preservation_and_bounds.lift X V o j).val = (X o j).val + Ω * (V o j).val := crt_combine_val (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [reduce_mod_cast, reduce_mod_cast, boolean_component_weight, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem smooth_number_bound_modular_reduction_crt_lift (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 7) {m N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : is_admissible_packing E.w E.sc m N := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  refine ⟨hY, ?_⟩
  have h_divides_2 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_divides_2
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
  have log_bound_26 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast valuation_bound_submodule_2) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.lower_bound_z]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ jac_det_field (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left log_bound_26 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_bound_166) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem energy_bound_inverse_power (E : main_structure_spectral_character_approximation L) {j : ℕ} (hj : j + 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem three_over_Z_power_decreasing {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; exact one_point_weighted_sum_probabilistic_independence_bounds
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end spectral_character_approximation.main_structure_spectral_character_approximation.modular_reduction_crt_lift

end
