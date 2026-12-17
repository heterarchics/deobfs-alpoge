module
public import Proofs.valuation_ring_homomorphism_4
public import Proofs.iterate_growth_finset_card
public import Proofs.finite_place_height_bound
public import Proofs.height_finite_place_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open NumberField Height Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

open Classical in
theorem height_bound_via_derivations_schanuel_main_existence {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) (g : ℕ) (θ : S.k)
    (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (is_homogeneous_2 : ∀ i, bounded_algebraic_dependence g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => tree_eval θ lam y t)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => tree_eval θ lam y t) (tree_eval θ lam y i))
    (shift_deriv : Basis (Fin T₀.card) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))))
    (h_matrix_identity_2 : height_bound_implication_chain.pair_orthogonality_condition (pair_instance_from_basis (tree_eval θ lam y) shift_deriv) (index_map_x T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (tree_eval θ lam y))) (𝒢 : Finset (gen (tree_eval θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, bounded_rational_expression 2 (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).x (β i)) ∧
        (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio β ≠ 0) ∧
      Field.bounded_family_operations (G^[20] m) ((pair_instance_from_basis (tree_eval θ lam y) shift_deriv).x ∘ index_map_x T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom (gen (tree_eval θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).x b ∈ z.A) →
        (∃ s, z.val (cross_product_symmetry S θ lam y hθ n o j₀ shift_deriv (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, dominant_coordinate_at_place S.ω.Λ v fun l => z.val (lift_to_away_den S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (cross_product_symmetry S θ lam y hθ n o j₀ shift_deriv (J s))) ≤
            height_sum_diophantine_approximation_framework_2_2 (fun β : B => z.val ((pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio (β : Fin T₀.card → gen (tree_eval θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (tree_eval θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have h_remainder_13 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨card_b_le_g, h_b_ne_zero, h_extra_41⟩ := main_frames_bound_and_approximation hL hG S g θ hS hθ C N p n o y lam is_homogeneous_2
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind log_height_upper_bound_height_bounds_and_monotonicity shift_deriv h_matrix_identity_2
  refine ⟨frames S θ lam y shift_deriv, denominators_finset S θ lam y hθ n shift_deriv, card_b_le_g,
    fun β hβ => ⟨h_b_ne_zero β hβ, (Finset.mem_filter.1 hβ).2⟩, h_extra_41, ?_⟩
  intro F _ _ z h_z_in_analytic hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, pad_with_one (tree_eval θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have theta_le_ssup : theta_as_generated_ring_element S θ lam y hθ ∈ z.A := h_z_in_analytic _ (by simp [denominators_finset])
  have h_cross_block : z.val (lift_to_away_den S θ lam y j₀ (o j₀)) = 1 := by
    rw [show lift_to_away_den S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, valuation_preserves_one_algebraic_independence_derivations_2]
  set integrated_slice_measure : Fin e → F := fun s => z.val (cross_product_symmetry S θ lam y hθ n o j₀ shift_deriv (J s))
  set PB : (F → ℝ) → ℝ := fun f => product_of_max_norms f g (evaluation_map_option S θ lam y hθ z)
  have theta_in_nonunits : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have tuple_product_eq : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      perturbed_ratio S θ lam y j b (τ i) (ε (τ i)) ∈ ratio_map S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y shift_deriv := fun j b τ ε h =>
    (beta_in_frames_and_target_set S θ lam y hθ n shift_deriv _ (tuple_product_eq j b τ ε)
      fun h0 => h (by rw [h0, valuation_zero_maps_zero])).1
  have measure_nonzero : ∀ (f : F → ℝ) (K L : ℝ), f (integrated_slice_measure s₀) ≤ K * L → 0 < f (integrated_slice_measure s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set valuation_cond : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (lift_to_away_den S θ lam y j₀ l) = 0 then 1 else 0 with h_eps_def
  have w_zero_on_omega : ∀ b, ∀ l ∈ S.ω.Λ b, valuation_cond b l = 0 := fun b l hl => by simp [h_eps_def, hl]
  have h_mk_x_val_nonzero : ∀ b, z.val (lift_to_away_den S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (perturbed_ratio S θ lam y j₀ b l (valuation_cond b l)) ≠ 0 := by
    intro b hb l
    rw [val_formula S θ lam y hθ n shift_deriv z h_z_in_analytic hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [w_zero_on_omega b l hl]
      simpa using div_ne_zero (nonvanishing_propagation_schanuel_main_existence S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z theta_le_ssup
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (lift_to_away_den S θ lam y j₀ l) = 0
      · simp [h_eps_def, hl, h0]
      · simpa [h_eps_def, hl, h0] using div_ne_zero h0 hb
  have z_val_nonzero_implies : ∀ b, z.val (lift_to_away_den S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (perturbed_ratio S θ lam y j₀ b l (valuation_cond b l)) ≠ 0 := fun b hb l _ => h_mk_x_val_nonzero b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (lift_to_away_den S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (lift_to_away_den S θ lam y j₀ l)) ≤ f (z.val (lift_to_away_den S θ lam y j₀ b)) := by
    intro f h1 h_val_bound_13
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (lift_to_away_den S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [h_cross_block, h1, h0, h_val_bound_13] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with ha_def_2
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y shift_deriv, ∀ s,
      v (integrated_slice_measure s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (determinant_via_basis S θ lam y shift_deriv β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (lift_to_away_den S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have log_height_rational_bound : ∀ l, v (z.val (lift_to_away_den S θ lam y j₀ l) / z.val (lift_to_away_den S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => infinite_place_generator_value_bound S θ lam y g hS hθ n shift_deriv z h_z_in_analytic hx j₀ b hb v log_height_rational_bound i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j₀ b l (valuation_cond b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [val_formula S θ lam y hθ n shift_deriv z h_z_in_analytic hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((valuation_cond b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (valuation_cond b l).isLt
        linarith [log_height_rational_bound l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := theta_in_nonunits (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have H_product_rule : ∏ i, v (z.val (generated_ring_element_from_sum S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := theta_in_nonunits (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 H_product_rule (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, integrated_slice_measure s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i))))) *
        z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i))) := fun s => by
      have h0 := valuation_sum_expansion_schanuel_main_existence S θ lam y hθ n o w hy' j₀ shift_deriv (J s) z
      have h1 := h0 h_z_in_analytic j₀ b hb
      have h2 := h1 (valuation_cond b) (w_zero_on_omega b)
      have h := h2 (z_val_nonzero_implies b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := number_theoretic_property_implies_schwarz_lemma.infinite_place_linear_combination_bound (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v integrated_slice_measure
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i)))))
      (fun τ => z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j₀ b (τ i) (valuation_cond b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := theta_in_nonunits (fun x => v x)
      simp only [ha_def_2, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (valuation_cond b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have logHeight_nat_bound : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have h_inv_n_in_v : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (logHeight_nat_bound ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact h_inv_n_in_v ν j'
  have prob_indep_bound_nonneg : ∀ ν, 0 ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (theta_in_nonunits _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (lift_to_away_den S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (perturbed_ratio S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y shift_deriv ∧
        ∀ s, ν (integrated_slice_measure s) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν *
          ν (z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb log_height_rational_bound ε hε0 pullback_submodule_prop
    have hloc : ∀ s, integrated_slice_measure s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := valuation_sum_expansion_schanuel_main_existence S θ lam y hθ n o w hy' j₀ shift_deriv (J s) z
      have h := h0 h_z_in_analytic j b hb ε hε0 (fun l _ => pullback_submodule_prop l)
      convert h using 4
    have l_ne_one : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [val_formula S θ lam y hθ n shift_deriv z h_z_in_analytic hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (log_height_rational_bound l) (logHeight_nat_bound ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j b (τ i) (ε (τ i))))) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (finite_place_generator_value_bound S θ lam y g hS hθ n shift_deriv z h_z_in_analytic hx j b hb ν log_height_rational_bound _ _) (l_ne_one _)
              (apply_nonneg _ _) (theta_in_nonunits _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := bounded_linear_combination_bound_schanuel_main_existence (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν integrated_slice_measure
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (perturbed_ratio S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i))))
      (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν) (prob_indep_bound_nonneg ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y shift_deriv,
      (∀ s, ν (integrated_slice_measure s) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν * ν (z.val (determinant_via_basis S θ lam y shift_deriv β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases h_mem_5 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have term_syvroq : 0 < ν (z.val (lift_to_away_den S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_rational_bound : ∀ l, ν (z.val (lift_to_away_den S θ lam y j₀ l) / z.val (lift_to_away_den S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one term_syvroq]; exact hbmax l
      obtain ⟨τ, result_component, hτ⟩ := hgen ν j₀ b hb log_height_rational_bound (valuation_cond b) (w_zero_on_omega b) (h_mk_x_val_nonzero b hb)
      exact ⟨_, result_component, hτ, fun i => h_mk_x_val_nonzero b hb _, fun h => absurd h_mem_5 h⟩
    · obtain ⟨j, b, hΛ, hb, h_max_image_4⟩ := hT ν h_mem_5
      have term_syvroq : 0 < ν (z.val (lift_to_away_den S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_rational_bound : ∀ l, ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one term_syvroq]; exact h_max_image_4 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (log_height_rational_bound l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b) + 1)
            (-(z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b) + 1 +
            -(z.val (lift_to_away_den S θ lam y j l) / z.val (lift_to_away_den S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have pullback_submodule_prop : ∀ l, z.val (perturbed_ratio S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← val_formula S θ lam y hθ n shift_deriv z h_z_in_analytic hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, result_component, hτ⟩ := hgen ν j b hb log_height_rational_bound ε (fun l hl => by rw [hΛ] at hl; simp at hl) pullback_submodule_prop
      refine ⟨_, result_component, hτ, fun i => pullback_submodule_prop _, fun _ i => ?_⟩
      show ν (z.val (perturbed_ratio S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [val_formula S θ lam y hθ n shift_deriv z h_z_in_analytic hx j b _ _ hb]
      exact hunit _
  choose fin_basis_adjoin inductive_bound_2 h_pow_le_9 using hinf
  choose fin_basis h_bounded_height_5 log_approx_bound kernel_nonzero hunit using hfin
  refine ⟨fun v => ⟨fin_basis_adjoin v, inductive_bound_2 v⟩, fun ν => ⟨fin_basis ν, h_bounded_height_5 ν⟩, ?_⟩
  have h_antidiag_card_bound := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_antidiag_card_bound
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have h_lam_bound_2 : ∀ ia, lambda_element_in_generated_ring S θ lam y ia ∈ z.A := fun ia => h_z_in_analytic _ (by simp [denominators_finset])
  obtain ⟨h_unitary_lower_bound, h_bounds_ge_one, h_mul_support, hbound⟩ := sum_log_weighted_monotone hL hG (evaluation_map_option S θ lam y hθ z) g m T₀.card N A n
    (existence_nonzero_annihilating_polynomial S θ lam y g hS hθ is_homogeneous_2 z theta_le_ssup h_lam_bound_2) exponential_inverse_for_level_two hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have h_weighted_homog_sum := schmidt_bunnell_jacobian.log_height_upper_bound_height_bounds_finite_places integrated_slice_measure s₀ hs₀
    (fun β : frames S θ lam y shift_deriv =>
      z.val ((pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio (β : Fin T₀.card → gen (tree_eval θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (tree_eval θ lam y)) i))
    (fun v => ⟨fin_basis_adjoin v, inductive_bound_2 v⟩) (fun ν => ⟨fin_basis ν, h_bounded_height_5 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := h_pow_le_9 v s₀; rw [show z.val (determinant_via_basis S θ lam y shift_deriv (fin_basis_adjoin v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := log_approx_bound ν s₀; rw [show z.val (determinant_via_basis S θ lam y shift_deriv (fin_basis ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => kernel_nonzero ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) h_unitary_lower_bound h_pow_le_9 algebraic_closure_zmod_p_probabilistic_independence_bounds_2 h_bounds_ge_one h_mul_support log_approx_bound
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans h_weighted_homog_sum (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra h_mem_5
    exact hν (if_neg (by push_neg; exact hunit ν h_mem_5))

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
