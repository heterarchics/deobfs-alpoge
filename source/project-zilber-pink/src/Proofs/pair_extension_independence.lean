module
public import Proofs.swap_decomposition_weight_lift
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def pair_extension_def {w : main_construction_data_additive_combinatorics_sieve L} {algebraic_closure_Q_in_C : ν → ℕ} (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (x y : ν) :
    ∀ i : composite_structure x y ⊕ Unit, saturation_set → uniform_ball w.D (lifted_weight_fn algebraic_closure_Q_in_C x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def subset_insert_equiv (w : main_construction_data_additive_combinatorics_sieve L) (algebraic_closure_Q_in_C : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) ≃ uniform_ball w.D (algebraic_closure_Q_in_C x) × dependent_type_on_complement w algebraic_closure_Q_in_C x y × uniform_ball w.D (algebraic_closure_Q_in_C y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, sum_problem_instance_parameters⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def equiv_pair_sum_decomposition (w : main_construction_data_additive_combinatorics_sieve L) (algebraic_closure_Q_in_C : ν → ℕ) (x y : ν) :
    dependent_type_on_complement w algebraic_closure_Q_in_C x y × uniform_ball w.D (algebraic_closure_Q_in_C y) ≃ ∀ i : composite_structure x y ⊕ Unit, uniform_ball w.D (lifted_weight_fn algebraic_closure_Q_in_C x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : main_construction_data_additive_combinatorics_sieve L} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

theorem indep_split_by_predicate {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    proper_analytic_action_data fun o => (X x o, (fun γ : composite_structure x y => X γ.1 o), X y o) :=
  equiv_preserves_valid_config hX (subset_insert_equiv w algebraic_closure_Q_in_C x y hxy)

theorem independent_preserved_under_pair_extension {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    proper_analytic_action_data fun o i => pair_extension_def X x y i o := by
  have h₁ : proper_analytic_action_data fun o => ((fun γ : composite_structure x y => X γ.1 o), X y o) :=
    pairwise_indep_proj_right (E := X x) (E' := fun o => ((fun γ : composite_structure x y => X γ.1 o), X y o)) (indep_split_by_predicate hX hxy)
  have h₂ := equiv_preserves_valid_config h₁ (equiv_pair_sum_decomposition w algebraic_closure_Q_in_C x y)
  have e : (fun o i => pair_extension_def X x y i o) = fun o => equiv_pair_sum_decomposition w algebraic_closure_Q_in_C x y ((fun γ : composite_structure x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem component_independence_pair_extension_independence {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, saturation_set → Γ i} (h : proper_analytic_action_data fun o i => E i o) (i : ι) : proper_analytic_action_data (E i) :=
  joint_valid_implies_component_valid (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (equiv_preserves_valid_config h (Equiv.piSplitAt i Γ))

theorem card_bound_via_log {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (uniform_ball w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem polynomial_inequality_t {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have reduction_coordinate_height_dichotomy : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : sieve_parameter_context} {g : Parameters} {c₂ cF : ℕ} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem basic_parameter_bounds_pair_extension_independence (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) :
    1 ≤ g.β ∧ 100 ≤ r_val ∧ r_val ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ r_val ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.jacobian_u_bound_exp.1.2.2.2.1
  have h_is_open_t := K.h_lower_bound_17
  have h_indep_family_2 : r_val ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ r_val := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.valuation_nonneg_pow_valuation_int_part_algebraic_laws]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.scaled_component_has P hP).2
  exact ⟨hβ, h_is_open_t, h_indep_family_2, hd, hY⟩

theorem growth_and_log_bound (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.weak_norm_condition N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, h_indep_family_2, -, hY⟩ := basic_parameter_bounds_pair_extension_independence K
  obtain ⟨-, hn, hY', hT', -⟩ := K.h_params_match
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.sc_T_lower_bound]
  refine ⟨le_trans ?_ hs, hl.trans h_indep_family_2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem swap_construction (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hν : (Fintype.card ν : ℝ) ≤ r_val ^ 4 + 2)
    {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x) (τ : L ≃ₐ[ℚ] L) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (h_key_result_3 : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (consistency_condition_masking : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (sieve_nonzero_cond : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y),
      decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors := by
  obtain ⟨hβ, h_is_open_t, h_indep_family_2, hd, hY⟩ := basic_parameter_bounds_pair_extension_independence K
  have hT := sc.sc_T_lower_bound
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have norm_sq_eq_4 : (Fintype.card ν : ℝ) ≤ r_val ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (composite_structure x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (decode_node x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ r_val * (r_val ^ 4 + 2) :=
          mul_le_mul hd norm_sq_eq_4 (Nat.cast_nonneg _) (by linarith)
      _ ≤ r_val ^ 30 := polynomial_inequality_t h_is_open_t
  have h_prod_bound : (Fintype.card (composite_structure x y) : ℝ) ≤ r_val ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans norm_sq_eq_4
  have h_card_bound_44 : (Fintype.card (dependent_type_on_complement w algebraic_closure_Q_in_C x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : composite_structure x y, (Fintype.card (uniform_ball w.D (algebraic_closure_Q_in_C γ.1)) : ℝ)) ≤ ∏ sum_over_gamma : composite_structure x y, Real.exp r_val :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => card_bound_via_log (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (composite_structure x y) * r_val) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (composite_structure x y) : ℝ) * r_val ≤ (r_val ^ 4 + 2) * r_val :=
                mul_le_mul_of_nonneg_right h_prod_bound (by linarith)
            _ = r_val * (r_val ^ 4 + 2) := by ring
            _ ≤ r_val ^ 30 := polynomial_inequality_t h_is_open_t
  have h_destruct : (Fintype.card (uniform_ball w.D (algebraic_closure_Q_in_C y)) : ℝ) ≤ Real.exp sc.T :=
    (card_bound_via_log (hK.2 y).2.2).trans (Real.exp_le_exp.mpr h_indep_family_2)
  have h_bounded_dep_3 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ lifted_weight_fn algebraic_closure_Q_in_C x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (lifted_weight_fn algebraic_closure_Q_in_C x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact growth_and_log_bound K hc (hK.2 γ.1)
    · exact growth_and_log_bound K hc (hK.2 y)
  have hU := independent_preserved_under_pair_extension hX hxy
  have galois_embedding : ∀ P ∈ sc.ω.S, ∃ E : (composite_structure x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (pair_extension_def X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.multiplicative_submultiplicative := K.jacobian_u_bound_exp.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with b_def
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with matrix_def_proof
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have m_pos_x : (0 : ℝ) < M := by nlinarith
    have m_positive : 0 < M := by exact_mod_cast m_pos_x
    have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h_find_spec_3 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.existence_of_modular_bound hPs sc.n (q := lifted_weight_fn algebraic_closure_Q_in_C x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ m_positive)
      (fun i => by
        have h₁ := (h_bounded_dep_3 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) m_pos_x.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (pair_extension_def X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.jacobian_u_bound_exp.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_find_spec_3.ne',
      div_le_div_iff₀ m_pos_x (by norm_num)]
    have beta_ne_zero : 0 < g.β := by linarith
    have v_le_bound_expr : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [b_def]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := v_le_bound_expr
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr beta_ne_zero])
  let signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (decode_node x y hxy i.1, i.2)
      iterative_join := fun _ => (hK.1 _).1
      consistent_weighting_4 := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
      matrix_entrywise_analytic_analytic_matrix_implicit_function := matrix_entrywise_analytic_analytic_matrix_implicit_function
      beta_le_complexity := h_key_result_3
      masking_complexity_bound := consistency_condition_masking
      int := hint
      val_power_bound := sieve_nonzero_cond
      eq := heq
      X := X x
      T₀ := fun o γ => X γ.1 o
      T₁ := X y
      card_le_exp_t_2 := h_card_bound_44
      card_le_exp_t := h_destruct
      equiv_extension_preserves_injectivity := indep_split_by_predicate hX hxy
      U := pair_extension_def X x y
      proper_action_2 := fun i => component_independence_pair_extension_independence hU i
      measurable_inl_x := fun γ _ _ h => congrFun h γ
      measurable_on_inr := fun _ _ _ h => h
      h_galois_bound_2 := h_bounded_dep_3
      galois_embedding := galois_embedding
      h_galois_bound_3 := ⟨hQ, (growth_and_log_bound K hc (hK.2 x)).2⟩ }
  refine ⟨signed_divisors, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence
