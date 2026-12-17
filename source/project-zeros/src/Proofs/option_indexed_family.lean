module
public import Proofs.elliptic_crt_lift
public import Proofs.finprod_independent_family
public import Proofs.fiber_cardinality_sieve

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_families
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def option_option_indexed_nat {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance option_option_indexed_nat_nezero {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (option_option_indexed_nat q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [option_option_indexed_nat] <;> infer_instance

def option_option_indexed_element {ι : Type} (a₀ a₁ : bounded_measurable_function L) (a : ι → bounded_measurable_function L) : Option (Option ι) → bounded_measurable_function L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def option_option_family_morphism {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : product_finite_type → vec_mod_q D q₀) (X₁ : product_finite_type → vec_mod_q D q₁)
    (X : ∀ z, product_finite_type → vec_mod_q D (q z)) : ∀ i, product_finite_type → vec_mod_q D (option_option_indexed_nat q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem energy_form_bound (E : main_structure_spectral_character_approximation L) {m q : ℕ} {a : bounded_measurable_function L} (h : E.parameter_size_constraints_complexity_degree_bounds m a q) :
    chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩

theorem multiset_join_associativity (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : bounded_measurable_function L)
    (a : ι → bounded_measurable_function L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : product_finite_type → vec_mod_q E.w.D q₀) (X₁ : product_finite_type → vec_mod_q E.w.D q₁) (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
    (hF : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_option_indexed_element a₀ a₁ a i) (option_option_indexed_nat q₀ q₁ q i)) (hU : E.family_independence (option_option_family_morphism X₀ X₁ X)) :
    E.ℛ.sieve_map_definition a₀ q₀ X₀ ⊞₂ E.ℛ.sieve_map_definition a₁ q₁ X₁ ⊞₂ E.product_construction_diophantine_approximation_main_10 a q X =
      E.product_construction_diophantine_approximation_main_10 (option_option_indexed_element a₀ a₁ a) (option_option_indexed_nat q₀ q₁ q) (option_option_family_morphism X₀ X₁ X) := by
  classical
  have := E.w.is_dense_field_ext
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.sieve_map_definition (option_option_indexed_element a₀ a₁ a i) (option_option_indexed_nat q₀ q₁ q i) (option_option_family_morphism X₀ X₁ X i) with hu
  obtain ⟨h_indep_subset, h_ae_linear⟩ := (indep_pi_iff (E := fun i => option_option_family_morphism X₀ X₁ X i)).1 hU
  have hN : ∀ i, is_nonpositive_on_special_set (u i) ∧ stabilizer_of_coloring (option_option_family_morphism X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.apply_satisfies _ (energy_form_bound E (hF i)) (hF i).2.2.2.2 (h_indep_subset i),
      E.ℛ.fix _ (energy_form_bound E (hF i)) (hF i).2.2.2.2 (h_indep_subset i)⟩
  let Z : Option (Option ι) → product_finite_type → (Σ i, vec_mod_q E.w.D (option_option_indexed_nat q₀ q₁ q i)) := fun i ω => ⟨i, option_option_family_morphism X₀ X₁ X i ω⟩
  have hfix : ∀ i, stabilizer_of_coloring (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_bound_75 : mutually_independent fun i : (Finset.univ : Finset (Option (Option ι))) => option_option_family_morphism X₀ X₁ X i.1 := by
    refine ⟨fun i => h_ae_linear.1 i.1, fun cc => ?_⟩
    have h1 := h_ae_linear.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), option_option_family_morphism X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, option_option_family_morphism X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => probability_x fun ω => option_option_family_morphism X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    additive_combinatorics_sieve.injective_map_composition h_bound_75 (fun α x => (⟨α.1, x⟩ : Σ i, vec_mod_q E.w.D (option_option_indexed_nat q₀ q₁ q i)))
  have homogeneous_lift_valuation_coefficient_matrix_encoding : conditional_lift_independence.independent_family_independent_family_triangular_decomposition Finset.univ u :=
    conditional_lift_independence.independent_family_measure_property one_point_weighted_sum_probabilistic_independence_bounds (fun i _ => ⟨(hN i).1, hfix i⟩)
  have h_set_eq_singleton : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
  change _ = span_of_finset_pairwise Finset.univ u
  rw [homogeneous_lift_valuation_coefficient_matrix_encoding.finprod_erase_two (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), h_set_eq_singleton,
    (homogeneous_lift_valuation_coefficient_matrix_encoding.mono (Finset.subset_univ _)).map]
  rfl

theorem card_D_le_S (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem power_intermediate (E : main_structure_spectral_character_approximation L) {m r e : ℕ} (h : E.good_norm_condition m r (E.P ^ e)) (h' : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4)) :
    E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) := by
  have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ lo_sq_bound
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem zmod_val_cast_eq_hom {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem swap_commutes (E : main_structure_spectral_character_approximation L) {ι : Type} {r e : ℕ} (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : product_finite_type) :
    E.lift_to_power r (option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q X Y)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.lift_to_power r (option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have moller_column_decomposition : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
    have modular_difference_expression_derivative : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
    funext j
    change E.lift_to_power (q := E.P ^ e * E.Υ ^ 2) r (E.add_mod_q X Y) o j =
      E.lift_to_power (q := E.P ^ e * E.Υ ^ 4) r (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [elliptic_crt_lift.is_zmod_reduction, elliptic_crt_lift.is_zmod_reduction]
    simp only [main_structure_spectral_character_approximation.add_mod_q, main_structure_spectral_character_approximation.lift_mod_n]
    rw [zmod_val_cast_eq_hom moller_column_decomposition, zmod_val_cast_eq_hom modular_difference_expression_derivative, map_add, map_add, map_natCast, map_natCast, elliptic_crt_lift.is_zmod_reduction,
      ← zmod_val_cast_eq_hom moller_column_decomposition]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_families

end
