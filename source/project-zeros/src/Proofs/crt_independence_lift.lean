module

public import Proofs.automorphism_energy
public import Proofs.zmod_product_swap_equiv
public import Proofs.cardinality_collision_bound
public import Proofs.injective_lifting_surjection
public import Proofs.bijective_modular_split

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem crt_decomposition_independence {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : product_finite_type → vec_mod_q D (Ω * M)) :
    uniform_random_variable X ↔ uniform_random_variable (shifted_pair (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := modular_arithmetic_decomposition.bijective_two_way_split D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact modular_arithmetic_decomposition.bijection_preserves_independence hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := modular_arithmetic_decomposition.bijection_preserves_independence h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem extend_independent_tuple_upward {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : product_finite_type → vec_mod_q D q₁)
    (hX : uniform_random_variable X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : product_finite_type → Θ) (f : vec_mod_q D q₁ → Θ → vec_mod_q D q₂),
      Indep X W ∧ uniform_random_variable (fun o => f (X o) (W o)) ∧
        probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, kernel_nonzero_2, f, hf⟩ := zmod_swap_and_equiv_fun_prod.zmod_truncation_lower_to_upper (D := D) h
  obtain ⟨W, hW, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Θ hX.1
  have h_ratio_le : uniform_random_variable (shifted_pair X W) := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, v_continuous_on⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Unit h_ratio_le.1
  have h3 := hf X W V (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_ratio_le, hV, v_continuous_on.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, independent_family_measure.indep_fst h3.1, h3.2⟩

theorem reduce_independent_tuple_downward {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : product_finite_type → vec_mod_q D q₂)
    (hX : uniform_random_variable X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : product_finite_type → Θ) (f : vec_mod_q D q₂ → Θ → vec_mod_q D q₁),
      Indep X W ∧ uniform_random_variable (fun o => f (X o) (W o)) ∧
        probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, kernel_nonzero_2, f, hf⟩ := zmod_swap_and_equiv_fun_prod.zmod_truncation_upper_to_lower (D := D) h
  obtain ⟨W, hW, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Θ hX.1
  have h_ratio_le : uniform_random_variable (shifted_pair X W) := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, v_continuous_on⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Unit h_ratio_le.1
  have h3 := hf X W V (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_ratio_le, hV, v_continuous_on.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, independent_family_measure.indep_fst h3.1, h3.2⟩

theorem universal_lifting_map_upward {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : vec_mod_q D q₁ → Θ → vec_mod_q D q₂),
      ∀ (X : product_finite_type → vec_mod_q D q₁) (W : product_finite_type → Θ) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ), uniform_random_variable (shifted_pair (shifted_pair X W) V) →
        uniform_random_variable (shifted_pair (fun o => f (X o) (W o)) V) ∧
          probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact zmod_swap_and_equiv_fun_prod.zmod_truncation_lower_to_upper h

theorem universal_projection_map_downward {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : vec_mod_q D q₂ → Θ → vec_mod_q D q₁),
      ∀ (X : product_finite_type → vec_mod_q D q₂) (W : product_finite_type → Θ) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ), uniform_random_variable (shifted_pair (shifted_pair X W) V) →
        uniform_random_variable (shifted_pair (fun o => f (X o) (W o)) V) ∧
          probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact zmod_swap_and_equiv_fun_prod.zmod_truncation_upper_to_lower h

theorem lift_top_mod_p_pow_r {k M : ℕ} [NeZero k] [NeZero M] (E : product_finite_type → vec_mod_q D k) (gauge_maps_and_lattice_decompositions : product_finite_type → vec_mod_q D M)
    (h : uniform_random_variable (shifted_pair E gauge_maps_and_lattice_decompositions)) :
    uniform_random_variable (fun o j => (((E o j).val + k * (gauge_maps_and_lattice_decompositions o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (gauge_maps_and_lattice_decompositions o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have complex_sign_to_zmod2 : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : vec_mod_q D k × vec_mod_q D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : vec_mod_q D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [complex_sign_to_zmod2] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨modular_arithmetic_decomposition.bijection_preserves_independence h hbij, fun o j => ?_⟩
  rw [complex_sign_to_zmod2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem exists_independent_witness {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, product_finite_type → Γ i)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : product_finite_type → Θ, uniform_random_variable W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Θ (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds)
  exact ⟨W, hW, hi.symm⟩

theorem exists_injective_lifting {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : product_finite_type → Θ)
    (hW : uniform_random_variable W) (h : Θ → Γ) (hH : uniform_random_variable (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), uniform_random_variable (shifted_pair (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact injective_lifting_existence.exists_injective_lifting W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem fiberwise_degree_bound {q : ℕ} [NeZero q] (X : product_finite_type → vec_mod_q w.D q) {Δ : Type} [Fintype Δ] (Z : product_finite_type → Δ)
    (hXZ : uniform_random_variable (shifted_pair X Z)) (infinite_place_coefficient_data : Δ → 𝓞 L) {bounded_analytic_matrix_approximation : ℕ} (hB : ∀ δ, basis_repr_max_nat_abs (w.basis_poly_term 1) (infinite_place_coefficient_data δ) ≤ bounded_analytic_matrix_approximation) :
    uniform_random_variable (shifted_pair (w.elementary_row_map 1 X (infinite_place_coefficient_data ∘ Z)) Z) ∧
      probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 X (infinite_place_coefficient_data ∘ Z)) o ≠ w.twisted_module_map 1 X o + infinite_place_coefficient_data (Z o)) ≤ Fintype.card w.D * bounded_analytic_matrix_approximation / q := by
  exact composed_map_cardinality_bound.fiberwise_degree_bound X Z hXZ infinite_place_coefficient_data hB

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
