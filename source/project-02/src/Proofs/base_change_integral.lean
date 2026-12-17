import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace base_change_adjoin_integral

open Module IntermediateField

theorem finrank_bound_by_natDegree {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have frame_derivative_formula : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff frame_derivative_formula.injective).2 frame_derivative_formula
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    frame_derivative_formula.injective (by have h' := congrArg Subtype.val hac; exact h')
  have hli : LinearIndependent k' (fun i => ε (v i)) := by
    have := B'.linearIndependent.comp j hj
    convert this using 1
    funext i
    simp [B', B, j, IsBaseChange.basis_apply, Basis.coe_extend]
  let w : Fin (finrank k N) → N' := fun i => ⟨ε (v i), hN _ (b i).2⟩
  have hw : LinearIndependent k' w := LinearIndependent.of_comp N'.subtype hli
  simpa using hw.fintype_card_le_finrank

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem mem_3 (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
    algebraMap K K' y ∈ Algebra.adjoin k' {algebraMap K K' x} := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

def hom (x : K) : Algebra.adjoin k {x} →+* Algebra.adjoin k' {algebraMap K K' x} where
  toFun y := ⟨algebraMap K K' y, mem_3 x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem to_function_integral (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem sup_det_log_bound (φ : K) (m : ℕ) (f : K) (hf : f ∈ height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k φ m) :
    algebraMap K K' f ∈ height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k' (algebraMap K K' φ) m := by
  have : height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k φ m ≤
      ((height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨to_function_integral φ y _ rfl h1, ?_⟩
    have := to_function_integral (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem submodule_2 (ω : Ω[K⁄k]) (hω : ω ∈ intermediate_submodule_field_extension_valuation k K) :
    KaehlerDifferential.map k k' K K' ω ∈ intermediate_submodule_field_extension_valuation k' K' := by
  simp only [intermediate_submodule_field_extension_valuation, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework k (O : Set K) ≤
      ((smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end base_change_adjoin_integral

theorem instance_field_extension_valuation_3 : prop_h_transfer_property_implication := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨h_push_eq, h_witness_81, total_coeff_degree⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := h_push_eq.symm
  have : FiniteDimensional k (intermediate_submodule_field_extension_valuation k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (intermediate_submodule_field_extension_valuation k' K') := ((hFG k' K').2 h_witness_81).1
  have hg' : transcendental_growth_condition k' K' (Module.finrank k' (intermediate_submodule_field_extension_valuation k' K')) :=
    ((hFG k' K').1 _).2 ⟨h_witness_81, rfl⟩
  have h_le_add : Module.finrank k (intermediate_submodule_field_extension_valuation k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (intermediate_submodule_field_extension_valuation k' K') := h_le_add ▸
    base_change_adjoin_integral.finrank_bound_by_natDegree (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => base_change_adjoin_integral.submodule_2 ω hω
  obtain ⟨⟨φ, hφ⟩, cubic_diophantine_bound_for_helper_fn⟩ := hg
  obtain ⟨pred_trace, pred_trace_bound, homogeneous_form_eval_diophantine_approximation_main_2⟩ := cubic_diophantine_bound_for_helper_fn φ hφ
  obtain ⟨h_trace_eq_rank, h_deriv_degree_le⟩ := total_coeff_degree φ pred_trace
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact h_trace_eq_rank (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, eval_diophantine_fn⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (intermediate_submodule_field_extension_valuation k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', filter_eval_clear_denominator⟩ :=
    (homogeneous_form_eval_diophantine_approximation_main_2.and (eval_diophantine_fn.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [h_deriv_degree_le] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := base_change_adjoin_integral.finrank_bound_by_natDegree
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k φ m) (height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k' (algebraMap K K' φ) m)
    fun f hf => base_change_adjoin_integral.sup_det_log_bound φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (height_bound_conjectures_2.integral_submodule_height_bound_conjectures_3 k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end bounded_height_framework.smooth_proper_integral_curve
