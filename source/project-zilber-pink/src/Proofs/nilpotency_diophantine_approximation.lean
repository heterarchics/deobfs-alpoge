import Proofs.good_triples_height
import Proofs.symplectic_approximation
import Proofs.height_bound_estimates_2
import Proofs.valuation_uniformizer
import Proofs.rational_denominator_bounds
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem lie_algebra_nilpotency_bound_height_bounds_and_theta_series_approximation (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} {c : ℕ} (s : spectral_gap_data (pair_well_formed g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, is_block_upper_triangular A) → spectral_gap_data 𝔩 N → spectral_gap_data (pair_well_formed g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ A ∈ pair_well_formed g 𝔲, omega_is_good γ.1 * A * omega_is_good γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).1 ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ hγ).1
    have := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [anti_commutes_with_J])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← int_to_rat_mul, mul_inv_cancel, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [make_tuple]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have fiber_norm_scaling := predicate_implies_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (pair_well_formed g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((pair_well_formed g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (fiber_norm_scaling hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (fiber_norm_scaling hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : pair_well_formed g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := pair_well_formed g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
namespace good_triples_height.L
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.derivation_eval_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence family_of_points seminorm_structure quotient_ker_one_minus_sigma_mod_range lie_subalgebra_construction mod_p_map algebraic_structure_data_centralizer_adjoin_approximation)
variable {g r : ℕ}

theorem diophantine_approximation_power {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (bounded_integer_linear_systems_result : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (height_bound_implications : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {lattice_height_bound : ℂ} (t0 : lattice_height_bound ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / lattice_height_bound) ^ z i := by
  classical
  have q_bracket_bound : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have h_one_le_n_2 : (1 : ℤ) ≤ N := by exact_mod_cast height_bound_implications
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have shift_two := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have finsupp_of_tuple : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := bounded_integer_linear_systems_result (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [height_bound_implications]⟩
      · exact ⟨by simp, fun i' => by simp [height_bound_implications]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [height_bound_implications],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (finsupp_of_tuple _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have double_poly_map : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => shift_two l (y.1 ▸ y.2)
        simp [m1, double_poly_map]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, q_bracket_bound, w ▸ y]
          · simp [w])⟩
  clear bounded_integer_linear_systems_result finsupp_of_tuple ne n1 shift_two hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using a_le_t_minus_invR_times_J_with_Q (.inl i)
  have integer_matrix_one : ∑ i, z i = 0 := by simpa using a_le_t_minus_invR_times_J_with_Q (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, complex_pow_sum_to_prod t0, integer_matrix_one, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases y0_in_domain_X : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ y0_in_domain_X)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [y0_in_domain_X, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := a_le_t_minus_invR_times_J_with_Q (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [complex_pow_sum_to_prod y0_in_domain_X, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem finsupp_weight_construction_diophantine_approximation_bounds_2 {M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {s : Finset (algebraic_structure_data_centralizer_adjoin_approximation r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => mod_p_map S.1 m.1)
    (c : optional_ordered_pair r → separating_model_data g M) (k : coefficient_sum_type g r M) : ∃ (q₀ : ℕ) (β β' : coefficient_sum_type g r M →₀ ℕ), 0 < q₀ ∧ equivalent_quadratic_forms 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := exists_denominator_bound_for_rational_matrix (of fun (m : s) (_ : Unit) => fin_enum_to_poly_ring k.1 ⬝ᵥ (e m).1 *ᵥ fin_enum_to_poly_ring k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (fin_enum_to_poly_ring k.1 ⬝ᵥ (e m).1 *ᵥ fin_enum_to_poly_ring k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (fin_enum_to_poly_ring k.1 ⬝ᵥ (e m).1 *ᵥ fin_enum_to_poly_ring k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (coefficient_sum_type g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (fin_enum_to_poly_ring k.1 ⬝ᵥ S *ᵥ fin_enum_to_poly_ring k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (fin_enum_to_poly_ring k.1 ⬝ᵥ S *ᵥ fin_enum_to_poly_ring k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, mod_p_map S m.1 • e m).1 *ᵥ v = ∑ m : s, mod_p_map S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have exp_decay_factor : (⟨S, hS⟩ : 𝔲) = ∑ m : s, mod_p_map S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (mod_p_map S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← exp_decay_factor] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (fin_enum_to_poly_ring none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (fin_enum_to_poly_ring k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem finite_dim_extension_bound (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : vector_field_and_frame_conditions, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 rho_image_in_ball m using h
  choose S c nonconstant_ideal using fun i => cons_zero_extend (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := factorial_le_f k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => nonconstant_ideal i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (rho_image_in_ball i)
theorem product_height_bound_galois_field_extension_polynomial_bounds (h0 : quotient_ker_one_minus_sigma_mod_range) (k : vector_field_and_frame_conditions) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    integer_bounded_by_99 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, integer_bounded_by_99 (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (pow_structure_compatibility_and_submodule_decomposition h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (height_mul_le_sum h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem main_nilpotency_result (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (X : lie_algebra_height_and_submodule.Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (gl_int_to_matrix_R : main_prop_statement_good_triples_height)
    (lc : ∀ g M, OpSubgroupStructure 7 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
      ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ approximation_growth_bounds.E 40 R) : pointwise_degree_bound := by
  classical
  intro g M lv r 𝔲 D R ⟨amf_construction, hn, hα, sp⟩
  have hM : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have hR : approximation_growth_bounds.growth_param_conditions R := le_trans (Nat.le_add_left _ g) ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans amf_construction.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans amf_construction.2
  have bad_reduction_condition : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, p_lifts_to_ring⟩ := height_bounds_and_theta_series_approximation.every_group_element_has_lift G l b
    (gl_int_to_matrix_R g M ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, bounded_integer_linear_systems_result⟩ := pade_approximation_main.linear_systems_implies_symplectic_idempotent (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R amf_construction
  have h_block_diag_support := le_refl R
  have factorial_bound_le := le_refl (approximation_growth_bounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, inverse_twelve_k_sq⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (coefficient_sum_type g r M)) +
    Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, quarter_min, hc⟩ := ((((polynomial_growth_bounds_5.const C).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).pow (approximation_growth_bounds.E 40 R)).add (polynomial_growth_bounds_5.const R)).bound_witness (c' := approximation_growth_bounds.E 45 R) (by
    rw [← inverse_twelve_k_sq, ← eB]; exact (approximation_growth_bounds.approximate_function (k := 44) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))))
  have M0 := lv.1
  generalize approximation_growth_bounds.E 40 R = c₁ at lc hc
  generalize approximation_growth_bounds.E 45 R = c₂ at quarter_min
  clear factorial_bound_le be hR amf_construction lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, structure_equiv_lift, ⟨s, cc, hs, x0, x1⟩, -⟩ := p_lifts_to_ring p pm
  clear p_lifts_to_ring
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T structure_equiv_lift.1)
  have t0 := (ht_nonneg_height_degree_bounds_3 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : coefficient_sum_type g r M → ℂ, ∀ k, theta_series_lie_algebra.co M T k = theta_series_lie_algebra.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, theta_series_lie_algebra.co M T k = theta_series_lie_algebra.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have coefficient_true_branch : ∀ i, theta_series_lie_algebra.monomial_two_var D.α (theta_series_lie_algebra.co M T) i = theta_series_lie_algebra.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [theta_series_lie_algebra.monomial_two_var, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, cell_lifting_data.θ, ← derivation_eval_structure.conj_implies_same_norm ((D.sep p pm T structure_equiv_lift.1).2 ⟨1, one_mem _, T, structure_equiv_lift, (theta_series_lie_algebra.gl_rep_one T).symm⟩), scaling_factor_existence, coefficient_true_branch, coefficient_true_branch,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ integer_bounded_by_99 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := logheight_eq_finrank_ratio h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, span_of_algebra_map_image, hβ⟩ := finsupp_weight_construction_diophantine_approximation_bounds_2 hs cc j
    obtain ⟨γ, f, g_at_base, hf⟩ := D.gen T structure_equiv_lift.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, span_of_algebra_map_image⟩, ⟨span_of_algebra_map_image.1.symm, fun S x => (span_of_algebra_map_image.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := diophantine_approximation_power (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (bounded_integer_linear_systems_result ι R A a x).2) bad_reduction_condition
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (coefficient_true_branch i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => g_at_base k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at a_le_t_minus_invR_times_J_with_Q
    refine ⟨q, a1, a2, a_le_t_minus_invR_times_J_with_Q ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [a_le_t_minus_invR_times_J_with_Q]
    refine (product_height_bound_galois_field_extension_polynomial_bounds h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [pow_structure_compatibility_and_submodule_decomposition h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((le_ht_structure_compatibility_and_submodule_decomposition h0 y _).trans hh) (nonneg_structure_compatibility_and_submodule_decomposition h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, iterated_shift_composition, lift_affine_point⟩ := finite_dim_extension_bound k (x := fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (number_theoretic_transfer.height_bound_thue_siegel.exp_one_over_8M2_pow_identity M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := product_sum_eval K
  have hU : ∀ j, integer_bounded_by_99 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (root_bound h0 K (lift_affine_point (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (lift_affine_point (some _)) (zpow_mem (lift_affine_point (some _)) _)⟩)
    ⟨structure_equiv_lift.1, lift_affine_point none, fun i => by rw [scaling_factor_existence, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, height_bounds_and_theta_series_approximation.bounded_specialization_main l D pm structure_equiv_lift (height_bounds_and_theta_series_approximation.lie_algebra_nilpotency_bound_height_bounds_and_theta_series_approximation l (bounded_degree_leq ((preserves_properties X D.symm).2 R sp)) _ N
    (height_bounds_and_theta_series_approximation.projection_decomposition_bound l height_bounds_and_theta_series_approximation.bottom_is_subalgebra structure_equiv_lift.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg_height_degree_bounds_3 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) quarter_min))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast iterated_shift_composition.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have a_le_t_minus_invR_times_J_with_Q := Finset.sum_le_card_nsmul Finset.univ (fun i : coefficient_sum_type g r M × coefficient_sum_type g r M => integer_bounded_by_99 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (height_mul_le_sum h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (lift_affine_point (some _))
      (zpow_mem (lift_affine_point (some _)) _)).trans (by
      have := pow_structure_compatibility_and_submodule_decomposition h0 K (x := u i.2) (lift_affine_point (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at a_le_t_minus_invR_times_J_with_Q
  rw [ht_eq_sum h0]
  have ackermann_bound_by_A := a_le_t_minus_invR_times_J_with_Q.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 ackermann_bound_by_A
  change _ + ∑ i : coefficient_sum_type g r M × coefficient_sum_type g r M, integer_bounded_by_99 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end good_triples_height.L
