import Proofs.subalgebra_noetherian_module

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties Filter

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : cone_data_transcendence_cone_existence k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem submodule_membership_characterization_witt_vector_dual_submodule {b : Fin (Y.M + 1)} {J : Submodule (Y.fin2_decompose b) K} {w : derivation_with_scalar_type k K} :
    w ∈ derivation_stabilizing_submodule Y b J ↔ (∀ a ∈ Y.fin2_decompose b, w.1 a ∈ Y.fin2_decompose b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.fin2_decompose b :=
  Iff.rfl

theorem mem_dual_iff_eval_in_subring {b : Fin (Y.M + 1)} {N : Submodule (Y.fin2_decompose b) (derivation_with_scalar_type k K)}
    {ω : Module.Dual K (derivation_with_scalar_type k K)} : ω ∈ dual_annihilator_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.fin2_decompose b :=
  Iff.rfl

theorem pair_smul_first_component (c : K) (w : derivation_with_scalar_type k K) (y : K) : apply_derivation_with_scalar (c • w) y = c * apply_derivation_with_scalar w y := by
  simp only [apply_derivation_with_scalar, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  ring

theorem span_equiv_scaled_shift {W : Type} [AddCommGroup W] [Module K W] (Y : cone_data_transcendence_cone_existence k K) (b : Fin (Y.M + 1))
    (E t : ℕ) {R : ℕ} (f : Fin R → W) :
    Submodule.span (Y.fin2_decompose b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i) =
      Submodule.span (Y.fin2_decompose b) (Set.range fun j : Fin (R * (Y.M + 1)) =>
        (Y.x b ^ (E + t))⁻¹ •
          (Y.x (finProdFinEquiv.symm j).2 ^ t • f (finProdFinEquiv.symm j).1)) := by
  have hb := Y.x_ne b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, b), ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (Y.x (finProdFinEquiv.symm j).2 / Y.x b) ^ t ∈ Y.fin2_decompose b :=
      pow_mem (div_x_b_mem_fractional_ideal Y b _) t
    have := Submodule.smul_mem (Submodule.span (Y.fin2_decompose b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i))
      (⟨_, hmem⟩ : Y.fin2_decompose b) (Submodule.subset_span ⟨(finProdFinEquiv.symm j).1, rfl⟩)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [Subalgebra.smul_def]
    simp only [smul_smul]
    congr 1
    rw [div_pow, pow_add, mul_inv, div_eq_mul_inv]
    ring

theorem unit_pair_in_congruence_module (b : Fin (Y.M + 1)) (J : Submodule (Y.fin2_decompose b) K) :
    ((0, 1) : derivation_with_scalar_type k K) ∈ derivation_stabilizing_submodule Y b J := by
  refine submodule_membership_characterization_witt_vector_dual_submodule.2 ⟨fun a _ => ?_, fun h _ => ?_, ?_⟩
  · simp
  · simp
  · simp

theorem eval_div_xb_in_subring {b : Fin (Y.M + 1)} {J : Submodule (Y.fin2_decompose b) K} {w : derivation_with_scalar_type k K}
    (hw : w ∈ derivation_stabilizing_submodule Y b J) (l : Fin (Y.M + 1)) : apply_derivation_with_scalar w (Y.x l) / Y.x b ∈ Y.fin2_decompose b := by
  obtain ⟨h1, -, h3⟩ := submodule_membership_characterization_witt_vector_dual_submodule.1 hw
  have hb := Y.x_ne b
  have key : w.1 (Y.x l) = w.1 (Y.x l / Y.x b * Y.x b) := by rw [div_mul_cancel₀ _ hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at key
  have : apply_derivation_with_scalar w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [apply_derivation_with_scalar, key]
    field_simp
    ring
  rw [this]
  exact add_mem (h1 _ (div_x_b_mem_fractional_ideal Y b l)) (mul_mem (div_x_b_mem_fractional_ideal Y b l) h3)

theorem element_in_subring_from_condition (hS : torsion_valuation_setup Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) {h : K}
    (hh : h ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b) : h ∈ Y.fin2_decompose b := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact homogeneous_component_index_bound hS.homogeneous (hS.subalgebra_inclusion b) l
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hx

theorem subring_scalar_mul_in_ideal {b : Fin (Y.M + 1)} {J : Submodule (Y.fin2_decompose b) K} {a h : K}
    (ha : a ∈ Y.fin2_decompose b) (hh : h ∈ J) : a * h ∈ J := by
  simpa [Subalgebra.smul_def] using J.smul_mem ⟨a, ha⟩ hh

theorem derivation_pow_formula_witt_vector_dual_submodule (D : Derivation k K K) {y : K} (hy : y ≠ 0) (m : ℕ) :
    D (y ^ m) = (m : K) * y ^ m * (D y / y) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem congruence_module_eval_bound {b : Fin (Y.M + 1)} {J : Submodule (Y.fin2_decompose b) K} {w : derivation_with_scalar_type k K} {E : ℕ}
    (hw : (Y.x b ^ E)⁻¹ • w ∈ derivation_stabilizing_submodule Y b J) {h : K} (hh : h ∈ J) (D : ℕ) :
    (w.1 (h * Y.x b ^ D) + (D : K) * w.2 * (h * Y.x b ^ D)) / Y.x b ^ (E + D) ∈ J := by
  obtain ⟨-, h2, h3⟩ := submodule_membership_characterization_witt_vector_dual_submodule.1 hw
  have hb := Y.x_ne b
  have hmem := add_mem (h2 h hh) (nsmul_mem (subring_scalar_mul_in_ideal h3 hh) D)
  convert hmem using 1
  rw [nsmul_eq_mul, Derivation.leibniz, derivation_pow_formula_witt_vector_dual_submodule _ hb]
  simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem derivation_chain_rule_multivar {N : ℕ} (x : Fin N → K) (D : Derivation k K K) (F : MvPolynomial (Fin N) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hs : ∀ j, aeval x (pderiv j (p * X i)) =
        aeval x (pderiv j p) * x i + if j = i then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hji : j = i
      · subst hji
        simp
        ring
      · simp [hji, Ne.symm hji, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem homogeneous_poly_euler_identity {N : ℕ} (x : Fin N → K) (w : derivation_with_scalar_type k K) {F : MvPolynomial (Fin N) k}
    {D : ℕ} (hF : F.IsHomogeneous D) :
    ∑ j, apply_derivation_with_scalar w (x j) * aeval x (pderiv j F) = w.1 (aeval x F) + (D : K) * w.2 * aeval x F := by
  have he := congrArg (aeval x) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at he
  rw [derivation_chain_rule_multivar, show (D : K) * w.2 * aeval x F = w.2 * ((D : K) * aeval x F) by ring, ← he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_derivation_with_scalar]
  ring

theorem approximation_by_homogeneous_polynomials (hF : eventual_polynomial_representation) (Y : cone_data_transcendence_cone_existence k K) (e : ℕ) {w : K}
    (hw : ∀ b, w / Y.x b ^ e ∈ Y.fin2_decompose b) :
    ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k, F.IsHomogeneous (e + t) ∧
      aeval Y.x F = Y.x c ^ t * w := by
  have := hF k K Y 1 0 e (fun _ => 1) w fun b => by
    have hm := Submodule.smul_mem (Submodule.span (Y.fin2_decompose b) (Set.range fun _ : Fin 1 =>
      (1 : K) / Y.x b ^ 0)) (⟨_, hw b⟩ : Y.fin2_decompose b) (Submodule.subset_span ⟨0, rfl⟩)
    convert hm using 1
    simp [Subalgebra.smul_def]
  filter_upwards [this] with t ht c
  obtain ⟨A, hA, hAx⟩ := ht c
  exact ⟨A 0, hA 0, by simpa using hAx.symm⟩

theorem homogeneous_degree_rewrite_witt_vector_dual_submodule {N : ℕ} {F : MvPolynomial (Fin N) k} {a c : ℕ} (h : a = c)
    (hF : F.IsHomogeneous a) : F.IsHomogeneous c :=
  h ▸ hF

theorem nonempty_solution_set_witt_vector_dual_submodule [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) (hT : uniform_submodule_generation)
    (hF : eventual_polynomial_representation) : Nonempty (IdealSheafDataStructure Y₀ Y g d b₀) := by
  classical
  obtain ⟨R, weighted_finsupp_sum_def, ν, hν⟩ := hT k K (derivation_with_scalar_type k K) Y (fun b => associated_submodule Y₀ Y g d b₀ b)
    (fun b => module_fg_alt b) (scaling_maps_between_indices_witt_vector_dual_submodule_2 hS)
  obtain ⟨P, E2, ω, hω⟩ := hT k K (Module.Dual K (derivation_with_scalar_type k K)) Y
    (fun b => dual_submodule_at_branch Y₀ Y g d b₀ b) (fun b => is_finitely_generated_witt_vector_dual_submodule hS b) (scaling_maps_between_indices_witt_vector_dual_submodule_3 hS)
  obtain ⟨S, lie_adjugation_intertwining, β, hβ⟩ := hT k K K Y (fun b => span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b)
    (fun b => module_fg b) (scalar_eventually_in_fg_module hS)
  have h_inv_power_in_submod : ∀ b i, (Y.x b ^ weighted_finsupp_sum_def)⁻¹ • ν i ∈ associated_submodule Y₀ Y g d b₀ b := fun b i => by
    rw [hν b]
    exact Submodule.subset_span ⟨i, rfl⟩
  have omega_in_span_bounded : ∀ b a, (Y.x b ^ E2)⁻¹ • ω a ∈ dual_submodule_at_branch Y₀ Y g d b₀ b := fun b a => by
    rw [hω b]
    exact Submodule.subset_span ⟨a, rfl⟩
  have h_beta_in_span : ∀ b l, (Y.x b ^ lie_adjugation_intertwining)⁻¹ • β l ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b := fun b l => by
    rw [hβ b]
    exact Submodule.subset_span ⟨l, rfl⟩
  have h_derivation_in : ∀ i l b, apply_derivation_with_scalar (ν i) (Y.x l) / Y.x b ^ (weighted_finsupp_sum_def + 1) ∈ Y.fin2_decompose b := fun i l b => by
    have := eval_div_xb_in_subring (h_inv_power_in_submod b i) l
    rw [pair_smul_first_component] at this
    convert this using 1
    have := Y.x_ne b
    rw [pow_succ]
    field_simp
  have h_continuous_theta : ∀ i a b, ω a (ν i) / Y.x b ^ (weighted_finsupp_sum_def + E2) ∈ Y.fin2_decompose b := fun i a b => by
    have := (mem_dual_iff_eval_in_subring.1 (omega_in_span_bounded b a)) _ (h_inv_power_in_submod b i)
    convert this using 1
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have := Y.x_ne b
    rw [pow_add]
    field_simp
  have huc : ∀ a b, ω a (0, 1) / Y.x b ^ E2 ∈ Y.fin2_decompose b := fun a b => by
    have := (mem_dual_iff_eval_in_subring.1 (omega_in_span_bounded b a)) _ (unit_pair_in_congruence_module b _)
    convert this using 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have h_beta_bound_2 : ∀ l b, β l / Y.x b ^ lie_adjugation_intertwining ∈ Y.fin2_decompose b := fun l b => by
    have := element_in_subring_from_condition hS b (h_beta_in_span b l)
    rwa [smul_eq_mul, inv_mul_eq_div] at this
  have hu : ∀ a, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E2 + t) ∧ aeval Y.x F = Y.x c ^ t * ω a (0, 1) :=
    fun a => approximation_by_homogeneous_polynomials hF Y E2 (huc a)
  have hB : ∀ l, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (lie_adjugation_intertwining + t) ∧ aeval Y.x F = Y.x c ^ t * β l :=
    fun l => approximation_by_homogeneous_polynomials hF Y lie_adjugation_intertwining (h_beta_bound_2 l)
  obtain ⟨t, flat_subproperty_from_valuation_separation, hut, hBt⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_all.2 hu).and (eventually_all.2 hB))).exists
  choose U obtain_witness_2 hu_prop using hut
  choose algebraic_dependence_decomposition h_m_bound h_special_eigvec using hBt
  let project_family_to_universe : Fin R → Fin S → Fin (Y.M + 1) → K := fun i l c' =>
    (ν i).1 (Y.x c' ^ t * β l) + ((lie_adjugation_intertwining + t : ℕ) : K) * (ν i).2 * (Y.x c' ^ t * β l)
  have hwk : ∀ i l c' b, project_family_to_universe i l c' / Y.x b ^ (lie_adjugation_intertwining + (weighted_finsupp_sum_def + t)) ∈
      Submodule.span (Y.fin2_decompose b) (Set.range fun l' => β l' / Y.x b ^ lie_adjugation_intertwining) := fun i l c' b => by
    have hh : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ lie_adjugation_intertwining)⁻¹ • β l) ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b :=
      subring_scalar_mul_in_ideal (pow_mem (div_x_b_mem_fractional_ideal Y b c') t) (h_beta_in_span b l)
    have := congruence_module_eval_bound (h_inv_power_in_submod b i) hh (lie_adjugation_intertwining + t)
    have e1 : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ lie_adjugation_intertwining)⁻¹ • β l) * Y.x b ^ (lie_adjugation_intertwining + t) =
        Y.x c' ^ t * β l := by
      have := Y.x_ne b
      rw [smul_eq_mul, div_pow, pow_add]
      field_simp
    rw [e1, show weighted_finsupp_sum_def + (lie_adjugation_intertwining + t) = lie_adjugation_intertwining + (weighted_finsupp_sum_def + t) by omega, hβ b] at this
    have h_set_eq_singleton : (Set.range fun l' => β l' / Y.x b ^ lie_adjugation_intertwining) =
        Set.range fun l' => (Y.x b ^ lie_adjugation_intertwining)⁻¹ • β l' := by
      congr 1
      funext l'
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [h_set_eq_singleton]
    exact this
  have hK : ∀ i l c', ∀ᶠ T in atTop, ∀ c, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l', (A l').IsHomogeneous (weighted_finsupp_sum_def + t + T)) ∧
        Y.x c ^ T * project_family_to_universe i l c' = ∑ l', aeval Y.x (A l') * β l' :=
    fun i l c' => hF k K Y S lie_adjugation_intertwining (weighted_finsupp_sum_def + t) β (project_family_to_universe i l c') (hwk i l c')
  have hσ : ∀ i l, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (weighted_finsupp_sum_def + 1 + (T + t)) ∧
        aeval Y.x F = Y.x c ^ (T + t) * apply_derivation_with_scalar (ν i) (Y.x l) :=
    fun i l => (tendsto_add_atTop_nat t).eventually (approximation_by_homogeneous_polynomials hF Y (weighted_finsupp_sum_def + 1) (h_derivation_in i l))
  have hθ : ∀ i a, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (weighted_finsupp_sum_def + E2 + (T + t)) ∧ aeval Y.x F = Y.x c ^ (T + t) * ω a (ν i) :=
    fun i a => (tendsto_add_atTop_nat t).eventually (approximation_by_homogeneous_polynomials hF Y (weighted_finsupp_sum_def + E2) (h_continuous_theta i a))
  obtain ⟨T, threshold_3, h_eventually_5, opaque_proposition_trivial_proof_2⟩ := ((eventually_all.2 fun i => eventually_all.2 (hσ i)).and
    ((eventually_all.2 fun i => eventually_all.2 (hθ i)).and
      (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 (hK i l)))).exists
  choose symmetric_positive_definite_imaginary h_bounds h_shimura_bounds using threshold_3
  choose relation_data_fast_growing_bounds_algebraic fast_growing_bound growth_bounds using h_eventually_5
  choose Af choose_witness_4 aux_bound_2 using opaque_proposition_trivial_proof_2
  have hkv : ∀ i m c' c, aeval Y.x (∑ pair_element, symmetric_positive_definite_imaginary i pair_element c * pderiv pair_element (algebraic_dependence_decomposition m c')) =
      Y.x c ^ t * ∑ l'', aeval Y.x (Af i m c' c l'') * β l'' := by
    intro i m c' c
    rw [map_sum]
    simp_rw [map_mul, h_shimura_bounds, mul_assoc, ← Finset.mul_sum]
    rw [homogeneous_poly_euler_identity Y.x (ν i) (h_m_bound m c'), h_special_eigvec, ← aux_bound_2 i m c' c]
    simp only [project_family_to_universe]
    ring
  refine ⟨{
    R := R * (Y.M + 1), P := P * (Y.M + 1), S := S * (Y.M + 1)
    e := weighted_finsupp_sum_def + (T + t) + 1, kf := E2 + (t - 1), eB := lie_adjugation_intertwining + t
    ν := fun j => Y.x (finProdFinEquiv.symm j).2 ^ (T + t) • ν (finProdFinEquiv.symm j).1
    ω := fun a => Y.x (finProdFinEquiv.symm a).2 ^ t • ω (finProdFinEquiv.symm a).1
    β := fun l => Y.x (finProdFinEquiv.symm l).2 ^ t • β (finProdFinEquiv.symm l).1
    σ := fun j l => symmetric_positive_definite_imaginary (finProdFinEquiv.symm j).1 l (finProdFinEquiv.symm j).2
    θ := fun j a => X (finProdFinEquiv.symm a).2 ^ t *
      relation_data_fast_growing_bounds_algebraic (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).2
    u := fun a => U (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    B := fun l => algebraic_dependence_decomposition (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    e_at_least_one := by omega
    h_one_le_e_b := by omega
    is_homogeneous := fun j l => homogeneous_degree_rewrite_witt_vector_dual_submodule (by omega) (h_bounds _ _ _)
    theta_homogeneous := fun j a => homogeneous_degree_rewrite_witt_vector_dual_submodule (by omega) ((isHomogeneous_X_pow _ t).mul (fast_growing_bound _ _ _))
    homogeneous_2 := fun a => homogeneous_degree_rewrite_witt_vector_dual_submodule (by omega) (obtain_witness_2 _ _)
    b_is_homogeneous_2 := fun l => h_m_bound _ _
    witt_vector_eval_eq := fun j l => by rw [h_shimura_bounds, pair_smul_first_component]
    aeval_theta_eq_omega := fun j a => by
      simp only [map_mul, map_pow, aeval_X, growth_bounds, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    valuation_of_one_minus_product := fun a => by simp only [hu_prop, LinearMap.smul_apply, smul_eq_mul]
    aeval_eq_beta := fun l => by rw [h_special_eigvec, smul_eq_mul]
    assoc_submodule_eq := fun b => (hν b).trans (by
      rw [Nat.add_sub_cancel]; exact span_equiv_scaled_shift Y b weighted_finsupp_sum_def (T + t) ν)
    kaehler_span_eq := fun b => (hω b).trans (by
      rw [show E2 + (t - 1) + 1 = E2 + t by omega]; exact span_equiv_scaled_shift Y b E2 t ω)
    span_eval_eq := fun b => (hβ b).trans (span_equiv_scaled_shift Y b lie_adjugation_intertwining t β)
    lift_preserves := fun j l => ?_ }⟩
  refine ⟨fun l' => if (finProdFinEquiv.symm l').2 = (finProdFinEquiv.symm j).2 then
      Af (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
        (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l').1 else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact homogeneous_degree_rewrite_witt_vector_dual_submodule (by omega) (choose_witness_4 _ _ _ _ _)
    · exact isHomogeneous_zero _ _ _
  · rw [hkv, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul, apply_ite (aeval Y.x), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, h_special_eigvec]
    ring

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
