import Proofs.smooth_jet_coupling
import Proofs.local_ring_stalk_subring
import Proofs.tensor_finrank_kahler

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : presentation_data_descent_data_frobenius_lifting k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem ratio_power_eventually_in_subalgebra (Y : presentation_data_descent_data_frobenius_lifting k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.invert_coordinate b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.invert_coordinate c := by
  have hq : Y.x b / Y.x c ∈ Y.invert_coordinate c := div_x_b_mem_fractional_ideal Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (div_x_b_mem_fractional_ideal Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨iterated_tower_bounds, h2⟩ := hy
    exact ⟨max T1 iterated_tower_bounds, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨iterated_tower_bounds, h2⟩ := hy
    refine ⟨T1 + iterated_tower_bounds, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + iterated_tower_bounds + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ iterated_tower_bounds * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem submodule_absorbs_subalgebra {c : Fin (Y.M + 1)} {N : Submodule (Y.invert_coordinate c) K} {r w : K}
    (hr : r ∈ Y.invert_coordinate c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem subalgebra_is_noetherian (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.invert_coordinate b) := by
  have : Algebra.FiniteType k (Y.invert_coordinate b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem module_fg (b : Fin (Y.M + 1)) : (span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem scalar_eventually_in_fg_module (hS : torsion_valuation_setup Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.invert_coordinate c := div_x_b_mem_fractional_ideal Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_rho_def_3
  have hρ : ρ ∈ Y.invert_coordinate b := hS.subalgebra_inclusion b (pow_mem (div_x_b_mem_fractional_ideal Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, eval_poly_divided_by_power Y₀ g d (b₀ b) l = ρ * eval_poly_divided_by_power Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [eval_poly_divided_by_power, h_rho_def_3, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := ratio_power_eventually_in_subalgebra Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact submodule_absorbs_subalgebra (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (submodule_absorbs_subalgebra (pow_mem hq _) h1) (submodule_absorbs_subalgebra (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := ratio_power_eventually_in_subalgebra Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact submodule_absorbs_subalgebra (hT T le_rfl) he

private theorem uniform_bound_from_finite_set {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨iterated_tower_bounds, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 iterated_tower_bounds, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem fg_via_injective_embedding {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.invert_coordinate b) M] (N : Submodule (Y.invert_coordinate b) M) (φ : M →ₗ[Y.invert_coordinate b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.invert_coordinate b) : N.FG := by
  have := subalgebra_is_noetherian Y b
  let ψ : (ι → Y.invert_coordinate b) →ₗ[Y.invert_coordinate b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.invert_coordinate b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem membership_characterization_witt_vector_dual_submodule {b : Fin (Y.M + 1)} {J : Submodule (Y.invert_coordinate b) K} {w : derivation_with_scalar_type k K} :
    w ∈ derivation_stabilizing_submodule Y b J ↔ (∀ a ∈ Y.invert_coordinate b, w.1 a ∈ Y.invert_coordinate b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.invert_coordinate b := Iff.rfl

private theorem dual_membership_characterization {b : Fin (Y.M + 1)} {N : Submodule (Y.invert_coordinate b) (derivation_with_scalar_type k K)}
    {ω : Module.Dual K (derivation_with_scalar_type k K)} : ω ∈ dual_annihilator_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.invert_coordinate b := Iff.rfl

private def dual_embedding_def (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) :
    derivation_with_scalar_type k K →ₗ[Y.invert_coordinate b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem dual_embedding_injective (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) :
    Function.Injective (dual_embedding_def Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.invert_coordinate b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := formally_smooth_jacobian.is_fraction_ring_of_subalgebra Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.invert_coordinate b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem module_fg_alt (b : Fin (Y.M + 1)) : (associated_submodule Y₀ Y g d b₀ b).FG := by
  refine fg_via_injective_embedding _ (dual_embedding_def Y b) (dual_embedding_injective Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := membership_characterization_witt_vector_dual_submodule.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (div_x_b_mem_fractional_ideal Y b i)

theorem scaling_maps_between_indices_witt_vector_dual_submodule_2 (hS : torsion_valuation_setup Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ associated_submodule Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ associated_submodule Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, left_kernel_of_one_minus_eps, hE⟩ := membership_characterization_witt_vector_dual_submodule.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.invert_coordinate c := div_x_b_mem_fractional_ideal Y c b
  have hα : Y.x c / Y.x b ∈ Y.invert_coordinate b := div_x_b_mem_fractional_ideal Y b c
  set D := w.1 with hd_def
  have bounded_le_A : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.invert_coordinate c := by
    intro i _
    have hi := div_x_b_mem_fractional_ideal Y b i
    obtain ⟨T1, h1⟩ := ratio_power_eventually_in_subalgebra Y b c (mul_mem hi (hA _ hα))
    obtain ⟨iterated_tower_bounds, h2⟩ := ratio_power_eventually_in_subalgebra Y b c (hA _ hi)
    refine ⟨max T1 iterated_tower_bounds, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_rho_def_3
  have hρ : ρ ∈ Y.invert_coordinate b := hS.subalgebra_inclusion b (pow_mem (div_x_b_mem_fractional_ideal Y₀ (b₀ b) (b₀ c)) d)
  have h_one_le_rho : ρ⁻¹ ∈ Y.invert_coordinate c := by
    rw [h_rho_def_3, ← inv_pow, inv_div]
    exact hS.subalgebra_inclusion c (pow_mem (div_x_b_mem_fractional_ideal Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, eval_poly_divided_by_power Y₀ g d (b₀ c) l = eval_poly_divided_by_power Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [eval_poly_divided_by_power, h_rho_def_3, div_pow]
    field_simp
  have rho_ne_zero : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have step_at : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (eval_poly_divided_by_power Y₀ g d (b₀ c) l) ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : eval_poly_divided_by_power Y₀ g d (b₀ b) l ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : eval_poly_divided_by_power Y₀ g d (b₀ c) l ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := scalar_eventually_in_fg_module hS b c _ (left_kernel_of_one_minus_eps _ hfb)
    obtain ⟨T, hT⟩ := ratio_power_eventually_in_subalgebra Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (eval_poly_divided_by_power Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (eval_poly_divided_by_power Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * eval_poly_divided_by_power Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (submodule_absorbs_subalgebra h_one_le_rho (submodule_absorbs_subalgebra (pow_mem hq _) he1))
      (submodule_absorbs_subalgebra (mul_mem (hT e (le_of_max_le_right he)) h_one_le_rho) hfc)
  have transitive_over_algebraic_closure : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.invert_coordinate c := by
    obtain ⟨T1, h1⟩ := ratio_power_eventually_in_subalgebra Y b c hE
    obtain ⟨iterated_tower_bounds, h2⟩ := ratio_power_eventually_in_subalgebra Y b c (hA _ hα)
    refine ⟨max T1 iterated_tower_bounds, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨auxiliary_plus_conjecture_implies_conjecture, h_mem_3⟩ := uniform_bound_from_finite_set _ _ bounded_le_A
  obtain ⟨vector_dominance_inequality, h_equivariant_perm⟩ := uniform_bound_from_finite_set _ _ step_at
  obtain ⟨carlson_prop, h_analyticity_3⟩ := transitive_over_algebraic_closure
  obtain ⟨E, subalgebra_le_e, hb_applied, e_le_c⟩ : ∃ E, auxiliary_plus_conjecture_implies_conjecture ≤ E ∧ vector_dominance_inequality ≤ E ∧ carlson_prop ≤ E :=
    ⟨max auxiliary_plus_conjecture_implies_conjecture (max vector_dominance_inequality carlson_prop), by omega, by omega, by omega⟩
  have h_chart_def : ∀ a ∈ Y.invert_coordinate c, (Y.x b / Y.x c) ^ E * D a ∈ Y.invert_coordinate c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h_mem_3 i (Finset.mem_univ _) E subalgebra_le_e
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have height_sum_bound_3 : ∀ h ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h_equivariant_perm l (Finset.mem_univ _) E hb_applied
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (submodule_absorbs_subalgebra r.2 hx) (submodule_absorbs_subalgebra (h_chart_def _ r.2) hx')
  refine ⟨E, membership_characterization_witt_vector_dual_submodule.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using h_chart_def a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using height_sum_bound_3 h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact h_analyticity_3 E e_le_c

theorem is_finitely_generated_witt_vector_dual_submodule [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (dual_submodule_at_branch Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.invert_coordinate b)
  obtain ⟨z, a, l, hloc⟩ := hS.growth_bound_local_lipschitz b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    witt_basis_construction hS.trdeg hloc
  choose t height_of_finite_family_nonneg ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => height_of_finite_family_nonneg j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (derivation_with_scalar_type k K) →ₗ[Y.invert_coordinate b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact fg_via_injective_embedding _ φ hφ fun ω hω j => (dual_membership_characterization.mp hω) _ (ht j)

theorem scaling_maps_between_indices_witt_vector_dual_submodule_3 (hS : torsion_valuation_setup Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ dual_submodule_at_branch Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ dual_submodule_at_branch Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.invert_coordinate c := div_x_b_mem_fractional_ideal Y c b
  have key : ∀ w ∈ associated_submodule Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.invert_coordinate c := by
    intro w hw
    obtain ⟨e1, he1⟩ := scaling_maps_between_indices_witt_vector_dual_submodule_2 hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.invert_coordinate b := by
      simpa [map_smul] using (dual_membership_characterization.mp hω) _ he1
    obtain ⟨T, hT⟩ := ratio_power_eventually_in_subalgebra Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := module_fg_alt (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := uniform_bound_from_finite_set G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.invert_coordinate c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, dual_membership_characterization.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
