module

public import Proofs.p_integral_qexp

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace modular_forms_core.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem valuation_log_index_multiplicative_p_integrality_derivatives (hx : x ≠ 0) (hz : z ≠ 0) : valuation_log_at w (x * z) = valuation_log_at w x + valuation_log_at w z := by
  simp only [valuation_log_at, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem valuation_of_power_p_integrality_derivatives (x : L) (n : ℕ) : valuation_log_at w (x ^ n) = n * valuation_log_at w x := by
  simp [valuation_log_at, WithZero.log_pow]

theorem valuation_of_inverse_p_integrality_derivatives (x : L) : valuation_log_at w x⁻¹ = -valuation_log_at w x := by simp [valuation_log_at]

theorem valuation_nonneg_iff_le_one_p_integrality_derivatives : 0 ≤ valuation_log_at w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, valuation_log_at]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, valuation_log_at]; simp

theorem valuation_factorial_upper_bound (e1 : 1 ≤ residue_char_at_height_one w) (μ : ℕ) : valuation_log_at w (μ.factorial : L) ≤ μ * residue_char_at_height_one w := by
  have := w.isPrime
  have relative_measure_of_cell_submodule : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [residue_char_at_height_one, h, valuation_log_at] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right relative_measure_of_cell_submodule⟩
  obtain ⟨v, t, twisted_coeval_term, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact twisted_coeval_term
  rw [e, Nat.cast_mul, Nat.cast_pow, valuation_log_index_multiplicative_p_integrality_derivatives (pow_ne_zero _ (by exact_mod_cast relative_measure_of_cell_submodule)) (by
    rintro h; simp [h] at t1), valuation_of_power_p_integrality_derivatives, valuation_log_at.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem exists_element_with_valuation_control (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (valuation_log_at w s : ℝ) ≤ max 0 (-(valuation_log_at w j : ℝ)) := by
  by_cases h : 0 ≤ valuation_log_at w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using valuation_nonneg_iff_le_one_p_integrality_derivatives.1 h, by simp [valuation_log_at]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, valuation_log_at])
    exact ⟨j⁻¹, inv_ne_zero this, valuation_nonneg_iff_le_one_p_integrality_derivatives.1 (by rw [valuation_of_inverse_p_integrality_derivatives]; omega), by simp [this], by simp [valuation_of_inverse_p_integrality_derivatives]⟩

def finite_support_weighted_sum_bounded (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ weighted_log_norm_sum_modular_forms_core b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem entropy_with_trivial_index (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem finite_support_weighted_sum_bounded.add (h : finite_support_weighted_sum_bounded a s) (h' : finite_support_weighted_sum_bounded b t) : finite_support_weighted_sum_bounded (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [weighted_log_norm_sum_modular_forms_core, add_mul]
    rw [finsum_add_distrib (entropy_with_trivial_index h.1) (entropy_with_trivial_index h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem weighted_sum_scalar_mul_p_integrality_derivatives (c : ℝ) : weighted_log_norm_sum_modular_forms_core (fun w => c * a w) = c * weighted_log_norm_sum_modular_forms_core a := by
  simp only [weighted_log_norm_sum_modular_forms_core, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem finite_support_weighted_sum_bounded.mul (h : finite_support_weighted_sum_bounded a s) {c : ℝ} (c0 : 0 ≤ c) : finite_support_weighted_sum_bounded (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (weighted_sum_scalar_mul_p_integrality_derivatives c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem finite_support_weighted_sum_bounded.le (h : finite_support_weighted_sum_bounded b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : weighted_log_norm_sum_modular_forms_core a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (entropy_with_trivial_index (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (entropy_with_trivial_index h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (log_abs_norm_pos w).le) (Nat.cast_nonneg _)).trans h.2

theorem nonneg_sum_of_nonneg (h0 : ∀ w, 0 ≤ a w) : 0 ≤ weighted_log_norm_sum_modular_forms_core a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (log_abs_norm_pos w).le) (Nat.cast_nonneg _)

theorem finite_support_from_vanishing (x : L) (h : ∀ w, valuation_log_at w x = 0 → a w = 0) : a.support.Finite :=
  (finite_nonzero_loci_in_height_one_spectrum x).subset fun w e z => e (h w z)

theorem height_sum_bound_p_integrality_derivatives (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    finite_support_weighted_sum_bounded (fun w => max 0 (-(valuation_log_at w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := finrank_mul_height_eq_logHeight j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(valuation_log_at w j : ℝ))) (log_abs_norm_pos w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, finite_support_from_vanishing j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem conjugate_product_decomposition (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, deg_lex_monomial_order, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (deg_lex_monomial_order.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def valuation_subring_iff_le_one (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem shapiro_height_bound (E : Ext) (W : ultrafilter_approximation) (ι : L →+* ℂ) {ξ : ℂ} (h_k_witness : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, finite_support_weighted_sum_bounded o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, valuation_subring_iff_le_one ι w O → ι c * ξ ∈ O) → 0 ≤ valuation_log_at w c + o w := by
  obtain ⟨d, x, d0, H⟩ := conjugate_product_decomposition E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := bound_on_bind_one_pow_lie_lattice_entry_bounds 0 z
    exact (map_ne_zero σ).2 h_k_witness z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * valuation_log_at w x, ⟨finite_support_from_vanishing x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [weighted_sum_scalar_mul_p_integrality_derivatives, weighted_log_norm_sum_modular_forms_core, height_one_spectrum_log_sum_valuation_height_bounds_5_3 x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := bound_on_bind_one_pow_lie_lattice_entry_bounds z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := bound_on_bind_one_pow_lie_lattice_entry_bounds u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← valuation_nonneg_iff_le_one_p_integrality_derivatives, valuation_log_index_multiplicative_p_integrality_derivatives (pow_ne_zero _ c0) x0, valuation_of_power_p_integrality_derivatives] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem difference_in_nonunits (h : valuation_subring_iff_le_one ι w O) {k : ℕ} {u v : ℂ} (c : approx_mod_integer ι w k u v) (ceiling_quotient_formula : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem c4_in_subring_p_integrality_derivatives (P : dual_pair_separation) (h : modular_j_invariant_ratio P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← j_invariant_two_definitions_agree, j_invariant_ratio, ← P.abbrev_polynomial_in_X, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← dual_pair_separation.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem main_result_assembly_p_integrality_derivatives (E : Ext) (W : ultrafilter_approximation) (hL : poincare_system_exists) (h_local_analytic_frac : Loc) : witt_vector_bound := by
  intro p hp i y U h_prime_lower_bound parameter_y_at_least_one y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y h_prime_lower_bound parameter_y_at_least_one y2
  have p0 := hp.out.pos
  choose μ one_le_I1 three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2 using fun t => C.order U τ t c
  have d := mdiff_of_core_data C.toCore c τ
  have J := nonvanishing_under_condition_p_integrality_derivatives c2
  obtain ⟨ρ, product_triple_homomorphism, product_triple_le, e⟩ := iterate_formula_via_limit p0 d (one_le_I1 _) J
  obtain ⟨-, -, -, -, -, z⟩ := vanishing_order_and_iterate_formula p d (one_le_I1 P.τ)
  replace one_le_Co_choice_cardinality_bounds_2 := one_le_Co_choice_cardinality_bounds_2 P.τ
  generalize μ P.τ = ν at product_triple_le e z one_le_Co_choice_cardinality_bounds_2
  have h_k_witness : (-p : ℂ) ^ ν * (ρ * j_invariant_shifted_product P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero product_triple_homomorphism (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have pair_zero_eq_encode_decode_state : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have different_ideal_multiplicity_bound : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * j_invariant_shifted_product P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at a_le_t_minus_invR_times_J_with_Q
    have := ((power_mul_preserves_property C.toCore c ha a1 a2).shift_deriv p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 a_le_t_minus_invR_times_J_with_Q
    rw [iterate_operator_scalar_mul _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := shapiro_height_bound E W ι h_k_witness (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (different_ideal_multiplicity_bound O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ pair_zero_eq_encode_decode_state, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using cross_entropy_sum C c h_prime_lower_bound J e h_k_witness z σ
  obtain ⟨t0, t1, t2⟩ := height_sum_bound_p_integrality_derivatives j
  obtain ⟨h_t_nonneg, nz_witness, h_t_prop_2⟩ := height_sum_bound_p_integrality_derivatives j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ residue_char_at_height_one w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → finite_support_weighted_sum_bounded (fun w : HeightOneSpectrum (𝓞 L) =>
      if valuation_log_at w (l : L) = 0 then 0 else residue_char_at_height_one w) (log l) := fun l h =>
    ⟨finite_support_from_vanishing l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, finite_support_weighted_sum_bounded (fun w => if valuation_log_at w j < 0 ∧ valuation_log_at w (6 * p : L) = 0 then residue_char_at_height_one w else 0) (binomial_poly_def p j) ∧
      0 ≤ binomial_poly_def p j := fun j => ⟨⟨finite_support_from_vanishing j fun w h => by simp [h], le_rfl⟩,
        nonneg_sum_of_nonneg fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have valuation_bound_submodule : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((h_t_prop_2.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hs w
      by_cases g : valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w j ∧ 0 ≤ valuation_log_at w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := power_mul_preserves_property (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact valuation_nonneg_iff_le_one_p_integrality_derivatives.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := h_local_analytic_frac O p A (R U τ) h_prime_lower_bound (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (valuation_nonneg_iff_le_one_p_integrality_derivatives.1 (show 0 ≤ valuation_log_at w (6 * p : L)⁻¹ by rw [valuation_of_inverse_p_integrality_derivatives]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (c4_in_subring_p_integrality_derivatives P (hj' ▸ (hO _).2 (valuation_nonneg_iff_le_one_p_integrality_derivatives.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => relation_transitivity_p_integrality_derivatives c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, ceiling_quotient_formula, a, b, c⟩ := main_theorem_chain_2_main_implication_chains Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(difference_in_nonunits hO a ceiling_quotient_formula hx).1, (difference_in_nonunits hO b ceiling_quotient_formula hx).1, fun v v0 => (difference_in_nonunits hO (c v v0) le_rfl hx).1⟩,
                  (one_le_I1 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (difference_in_nonunits hO a ceiling_quotient_formula hx).2, (difference_in_nonunits hO b ceiling_quotient_formula hx).2⟩) product_triple_le
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [valuation_of_inverse_p_integrality_derivatives, valuation_of_power_p_integrality_derivatives, valuation_log_at.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast three_le_two_pow_I1 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := exists_element_with_valuation_control w j
        obtain ⟨v, v0, v1, v2, v3⟩ := exists_element_with_valuation_control w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) pair_zero_eq_encode_decode_state)) fun O hO =>
          different_ideal_multiplicity_bound O u v ((hO _).2 u1) ((hO _).2 primrec_snd_unpair) ((hO _).2 v1) ((hO _).2 v2)
        rw [valuation_log_index_multiplicative_p_integrality_derivatives (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) pair_zero_eq_encode_decode_state), valuation_log_index_multiplicative_p_integrality_derivatives (pow_ne_zero _ u0) pair_zero_eq_encode_decode_state,
          valuation_of_power_p_integrality_derivatives, valuation_of_power_p_integrality_derivatives, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(main_theorem_chain_2_main_implication_chains Q h).1, (main_theorem_chain_2_main_implication_chains Q h).2.1, (main_theorem_chain_2_main_implication_chains Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (valuation_log_at w (ν.factorial : L) : ℝ) ≤ ν * residue_char_at_height_one w := by exact_mod_cast valuation_factorial_upper_bound ((W L).1 w).1 ν
        have f2 : valuation_log_at w (6 * p : L) = valuation_log_at w (2 : L) + valuation_log_at w (3 : L) + valuation_log_at w (p : L) := by
          rw [← valuation_log_index_multiplicative_p_integrality_derivatives two_ne_zero three_ne_zero, ← valuation_log_index_multiplicative_p_integrality_derivatives (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left witt_vector_generator_root_height_bounds_3_2 (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have relative_measure_of_cell_submodule : (37 : ℝ) ≤ p := by exact_mod_cast h_prime_lower_bound
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have q_times_H1_times_exp_le_H1_pi := le_self_pow₀ l1 three_ne_zero
  have H1_pi_plus_terms_le_exp_T : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have cp_log_q_times_H1_pi_le_q_times : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have q_bracket_bound := (q j).2
  have pm_identity := (q j').2
  have weight_bound_mul := ν.cast_nonneg (α := ℝ)
  rw [weighted_sum_scalar_mul_p_integrality_derivatives, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + binomial_poly_def p j + binomial_poly_def p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le q_bracket_bound, mul_nonneg D.le pm_identity]
  have valuation_subring_integral : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) weight_bound_mul))))
  refine le_of_mul_le_mul_left ?_ valuation_bound_submodule
  linarith [mul_le_mul_of_nonneg_right one_le_Co_choice_cardinality_bounds_2 valuation_subring_integral, mul_nonneg valuation_bound_submodule.le valuation_subring_integral, mul_nonneg weight_bound_mul valuation_subring_integral]

end
end modular_forms_core.B
