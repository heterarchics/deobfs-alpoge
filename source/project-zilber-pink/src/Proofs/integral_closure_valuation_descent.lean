import Proofs.bounded_valuation_subalgebra

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.cell_lifting_data.T

theorem newton_iteration_divisibility {B : Type*} [CommRing B] {π e e' : B} (h : π ∣ e ^ 2 - e) (h' : π ∣ e - e') (N : B → B)
    (hN : ∀ x, N x = 3 * x ^ 2 - 2 * x ^ 3) (m : ℕ) :
    π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e ∧
      π ^ (m + 1) ∣ N^[m + 1] e - N^[m] e := by
  have st : ∀ x, N x - x = (x ^ 2 - x) * (1 - 2 * x) := fun x => by rw [hN]; ring
  suffices H : π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e from
    ⟨H.1, H.2.1, H.2.2, by rw [Function.iterate_succ_apply', st]; exact H.1.mul_right _⟩
  induction m with
  | zero => simpa using ⟨h, h'⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize N^[m] e = x at *
    generalize N^[m] e' = y at *
    obtain rfl : y = x - π ^ (m + 1) * b := by rw [← hb]; ring
    refine ⟨⟨π ^ m * a ^ 2 * (4 * x ^ 2 - 4 * x - 3), ?_⟩, ⟨π ^ m * b * (-6 * a - 3 * b + 6 * x * b - 2 * π ^ (m + 1) * b ^ 2), ?_⟩,
      π ^ m * a * (1 - 2 * x) + c, ?_⟩
    · rw [hN]; linear_combination (4 * x ^ 2 - 4 * x - 3) * (x ^ 2 - x + π ^ (m + 1) * a) * ha
    · rw [hN, hN]; linear_combination (-6 * π ^ (m + 1) * b) * ha
    · linear_combination st x + (1 - 2 * x) * ha + hc

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem main_sum_filtration_bound {R : Subring F} [IsIntegrallyClosedIn R F] {x : L} (h : IsIntegral R x) : Algebra.trace F L x ∈ R := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := F) h)
  exact hy ▸ y.2

omit [FiniteDimensional F L] in
theorem is_integral_mono_integral_extension_automorphism {R R' : Subring F} (l : R ≤ R') {x : L} (h : IsIntegral R x) : IsIntegral R' x :=
  h.map_of_comp_eq (Subring.inclusion l) (RingHom.id L) rfl

omit [FiniteDimensional F L] in
theorem exists_poly_val_eq_rank_and_deriv_condition {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Finite ι] (V : ValuationSubring k) (B : Subring A)
    (hV : ∀ c ∈ V, algebraMap k A c ∈ B) (y : ι → A) (den : ∀ i, ∃ c : k, c ≠ 0 ∧ c • y i ∈ B) :
    ∃ d ∈ V, d ≠ 0 ∧ ∀ i, d • y i ∈ B := by
  choose c c0 hc using den
  obtain ⟨d, d0, hd⟩ := small V (fun o : Option ι => o.elim 1 c) fun o => by cases o <;> simp [c0]
  refine ⟨d, (V.valuation_le_one_iff _).mp (by simpa using hd none), d0, fun i => ?_⟩
  rw [← div_mul_cancel₀ d (c0 i), mul_smul, Algebra.smul_def]
  exact mul_mem (hV _ ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ (hd (some i)) zero_le'))) (hc i)

theorem integral_closure_dichotomy {k : Type*} [Field k] [IsAlgClosed k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
    (V : ValuationSubring k) (O R R' : Subring F) [IsIntegrallyClosedIn O F] [IsIntegrallyClosedIn R F]
    [IsIntegrallyClosedIn R' F] [IsFractionRing R F] (l : R ≤ O) (l' : R' ≤ O) (hV : ∀ c ∈ V, algebraMap k F c ∈ O)
    (den : ∀ a : F, ∃ c : k, c ≠ 0 ∧ c • a ∈ O)
    (restrict_upper : ∀ W : Submodule k F, W.FG → ∀ f : F →ₗ[k] k, ∃ c, ∀ y ∈ W, y ∈ O → V.valuation (f y) ≤ V.valuation c)
    (norm_bound_via_real_span : ∀ b : L, IsIntegral R b → ∃ c : F, IsIntegral R' (c • b) ∧ ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ R, ∀ a' ∈ R',
      ∀ o ∈ O, c * a - a' = η • o → ∃ w ∈ W, ∃ o' ∈ O, a - w = η • o')
    {π : k} (pi_ne_zero_3 : π ≠ 0) (h_pi_in_v : π ∈ V) (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε)
    {e e' : L} (he : IsIntegral R e) (coroot_commutes_with_other_e : IsIntegral R' e') (h : IsIntegral O (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral O (π⁻¹ • (e - e'))) : IsIntegral O (π⁻¹ • e) ∨ IsIntegral O (π⁻¹ • (e - 1)) := by
  classical
  set B := (integralClosure O L).toSubring
  have forall_D_C_c_t_R : ∀ a ∈ O, ∀ y ∈ B, a • y ∈ B := fun a ha y hy => IsIntegral.smul (⟨a, ha⟩ : O) hy
  have lift_to_module_element : ∀ c ∈ V, algebraMap k L c ∈ B := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F L, Algebra.algebraMap_eq_smul_one]; exact forall_D_C_c_t_R _ (hV c hc) _ (one_mem _)
  have mean_width : ∀ c ∈ V, ∀ y ∈ B, c • y ∈ B := fun c hc y hy => Algebra.smul_def c y ▸ mul_mem (lift_to_module_element c hc) hy
  let ϖ : B := ⟨_, lift_to_module_element π h_pi_in_v⟩
  have matrix_map_subtype : ∀ (m : ℕ) (w : B), (ϖ ^ m * w).1 = (π ^ m) • w.1 := fun m w => by rw [Algebra.smul_def, map_pow]; rfl
  have dvd_map : ∀ x : B, π⁻¹ • x.1 ∈ B → ϖ ∣ x := fun x hx =>
    ⟨⟨_, hx⟩, Subtype.ext (by rw [← pow_one ϖ, matrix_map_subtype, pow_one, smul_inv_smul₀ pi_ne_zero_3])⟩
  let N : B → B := fun x => 3 * x ^ 2 - 2 * x ^ 3
  set E : B := ⟨e, is_integral_mono_integral_extension_automorphism l he⟩
  set E' : B := ⟨e', is_integral_mono_integral_extension_automorphism l' coroot_commutes_with_other_e⟩
  have it := newton_iteration_divisibility (e := E) (e' := E') (dvd_map _ h) (dvd_map _ h') N fun _ => rfl
  have nonsingular_jacobian_condition : ∀ (S : Subring F) (x : B), IsIntegral S x.1 → ∀ m, IsIntegral S (N^[m] x).1 := fun S x hx m => by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((isIntegral_natCast 3).mul (ih.pow 2)).sub ((isIntegral_natCast 2).mul (ih.pow 3))
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral R F L
  have le_power_sum_bound : ∀ i, b i ∈ B := fun i => is_integral_mono_integral_extension_automorphism l (hb i)
  obtain ⟨u, ex⟩ : ∃ u : s → L, ∀ x : L, x = ∑ i, Algebra.trace F L (x * b i) • u i :=
    ⟨(Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b, fun x => by
      conv_lhs => rw [← ((Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b).sum_repr x]
      simp only [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]⟩
  have h_lattice : ∀ y : L, ∃ c : k, c ≠ 0 ∧ c • y ∈ B := fun y => by
    obtain ⟨d, -, d0, hd⟩ := exists_poly_val_eq_rank_and_deriv_condition V O hV (b.repr y) fun i => den _
    refine ⟨d, d0, ?_⟩
    rw [← b.sum_repr y, Finset.smul_sum]
    exact sum_mem fun i _ => smul_assoc d (b.repr y i) (b i) ▸ forall_D_C_c_t_R _ (hd i) _ (le_power_sum_bound i)
  let t : s → F →ₗ[k] L := fun i => (LinearMap.toSpanSingleton F L (u i)).restrictScalars k
  choose c hc W fg hW using fun i => norm_bound_via_real_span _ (hb i)
  obtain ⟨d, formal_derivative_lift, d0, hd⟩ := exists_poly_val_eq_rank_and_deriv_condition V B lift_to_module_element u fun i => h_lattice _
  obtain ⟨ε, ε0, hε⟩ := valuation_divisibility_in_subring V B lift_to_module_element h_lattice (fun W fg f => by
    obtain ⟨c, hc⟩ := (bounded_on V {y // y ∈ W ∧ y ∈ B}).sum_mem (t := Finset.univ)
      (f := fun i y => f (Algebra.trace F L (y.1 * b i) • u i)) fun i _ => by
        obtain ⟨c, hc⟩ := restrict_upper _ (fg.map (((Algebra.trace F L).comp (LinearMap.mulRight F (b i))).restrictScalars k)) (f.comp (t i))
        exact ⟨c, fun y => hc _ ⟨y, y.2.1, rfl⟩ (main_sum_filtration_bound (mul_mem y.2.2 (le_power_sum_bound i)))⟩
    exact ⟨c, fun y h h' => by simpa only [Finset.sum_apply, ← map_sum, ← ex] using hc ⟨y, h, h'⟩⟩)
    (Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i))
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_iSup _ fun i => (fg i).map _)) pi_ne_zero_3
  obtain ⟨ε', epsilon_bound, hε'⟩ := small V ![ε, 1] (by simp [Fin.forall_fin_two, ε0])
  obtain ⟨m, hm⟩ := arch (ε' * d) (mul_ne_zero epsilon_bound d0)
  have valuation_lt_epsilon : V.valuation (π ^ m / d) < V.valuation ε' := by
    rwa [map_div₀, div_lt_iff₀ (V.valuation.pos_iff.mpr d0), ← map_mul]
  have ring_hom_2 : π ^ m / d ∈ V := (V.valuation_le_one_iff _).mp (valuation_lt_epsilon.le.trans (by simpa using hε' 1))
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -⟩ := it m
  replace h₁ : (N^[m] E).1 ^ 2 - (N^[m] E).1 = _ := (congrArg Subtype.val h₁).trans (matrix_map_subtype ..)
  replace h₂ : (N^[m] E).1 - (N^[m] E').1 = _ := (congrArg Subtype.val h₂).trans (matrix_map_subtype ..)
  replace h₃ : (N^[m] E).1 - e = algebraMap k L π * a₃ := congrArg Subtype.val h₃
  choose w degree_weight_witt_verschiebung_filtration o nhds_eventually ho using fun i => hW i _ (pow_mem h_pi_in_v (m + 1)) _ (main_sum_filtration_bound ((nonsingular_jacobian_condition R E he m).mul (hb i))) _
    (main_sum_filtration_bound ((nonsingular_jacobian_condition R' E' coroot_commutes_with_other_e m).mul (hc i))) _ (main_sum_filtration_bound (mul_mem a₂.2 (is_integral_mono_integral_extension_automorphism l' (hc i)) : _ ∈ B)) (by
      rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ← map_sub, ← sub_mul, h₂, smul_mul_assoc, LinearMap.map_smul_of_tower])
  have block_count_with_ceil : ∑ i, o i • d • u i ∈ B := sum_mem fun i _ => forall_D_C_c_t_R _ (nhds_eventually i) _ (hd i)
  have hx_lower_bound := (N^[m] E).2
  have morphism_to_option_family : (N^[m] E).1 - π • (π ^ m / d) • ∑ i, o i • d • u i ∈ Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i) := by
    rw [ex (N^[m] E).1, smul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.mem_sup_right (Submodule.sum_mem_iSup fun i => ⟨w i, degree_weight_witt_verschiebung_filtration i, ?_⟩)
    rw [smul_comm (o i), smul_smul, mul_assoc, div_mul_cancel₀ _ d0, ← pow_succ', ← smul_assoc, ← ho, ← sub_smul, sub_sub_cancel]
    rfl
  generalize (N^[m] E).1 = x at *
  generalize ∑ i, o i • d • u i = g at *
  have theta_integral := mean_width _ ring_hom_2 _ block_count_with_ceil
  have Y_function_t_eq_s_plus_one := sub_mem hx_lower_bound (mean_width _ h_pi_in_v _ theta_integral)
  have pi : algebraMap k L π⁻¹ * algebraMap k L π = 1 := by rw [← map_mul, inv_mul_cancel₀ pi_ne_zero_3, map_one]
  have indicator_vec : algebraMap k L (π ^ m / d) * algebraMap k L d = algebraMap k L π ^ m := by
    rw [← map_mul, div_mul_cancel₀ _ d0, map_pow]
  refine (hε _ morphism_to_option_family _ (sub_mem morphism_to_option_family (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))) Y_function_t_eq_s_plus_one (sub_mem Y_function_t_eq_s_plus_one (one_mem _)) _
    (valuation_lt_epsilon.trans_le (hε' 0)) ⟨_, mean_width _ h_pi_in_v _ (sub_mem (mean_width _ formal_derivative_lift _ a₁.2) (mul_mem block_count_with_ceil (add_mem hx_lower_bound (sub_mem Y_function_t_eq_s_plus_one (one_mem _))))), ?_⟩).imp
    (fun k => ?_) fun k => ?_
  · simp only [Algebra.smul_def, map_pow] at h₁ ⊢
    linear_combination h₁ - algebraMap k L π * a₁ * indicator_vec
  all_goals
    have := sub_mem (add_mem k theta_integral) a₃.2
    refine (show _ ∈ B from Set.mem_of_eq_of_mem ?_ this)
    simp only [Algebra.smul_def]
    linear_combination -algebraMap _ L π⁻¹ * h₃ + (algebraMap _ L (π ^ m / d) * g - a₃) * pi

end almost_complex_lattice_automorphic.cell_lifting_data.T
