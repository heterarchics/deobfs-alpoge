import Proofs.k_data_frame_bundle
import Proofs.integral_closure_derivations
set_option autoImplicit false
set_option linter.deprecated false

open IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
namespace ideal_saturation_main_theorems.K.non_integer_endomorphism_implies_property
variable {k E K σ : Type} [Field k] [Field E] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}
theorem half_rank {D : σ → Derivation k K K} {u : σ → K} (s : σ → K) (h : ∀ a b, ∃ t ∈ O, D a (u b) = s b * t) : O.valuation (wronskian_2x2 D u) ≤ O.valuation (∏ b, s b) := by
  choose t m e using h
  rw [wronskian_2x2, show (Matrix.of fun a b => D a (u b)) = Matrix.of fun a b => s b * Matrix.of t a b from Matrix.ext e, Matrix.det_mul_row, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [Matrix.det_apply']
  exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => m _ _)
theorem den (A : Subalgebra k K) [IsFractionRing A K] (fg : A.FG) (D : σ → Derivation k K K) : ∃ c ≠ (0 : K), ∀ i, ∀ a ∈ A, (c • D i) a ∈ A := by
  obtain ⟨S, hS⟩ := fg
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun q : σ × S => D q.1 q.2
  refine ⟨(c : A), fun z => nonZeroDivisors.ne_zero c.2 (Subtype.ext z), fun i a m => ?_⟩
  rw [← hS] at m
  induction m using Algebra.adjoin_induction with
  | mem a m =>
    obtain ⟨b, e⟩ := h (i, ⟨a, m⟩)
    exact (show (b : K) = (((c : A) : K) • D i) a from e) ▸ b.2
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem (hS ▸ u) q) (mul_mem (hS ▸ v) p)
theorem transcendence_basis_index_has_ordering [CharZero k] (adjugate_times_eval : derivation_valuation_dichotomy_derivation_approximation_framework) {z : σ → K} {D : σ → Derivation k K K} (G_composition : tangent_space_structure z D) (height_data_distance : derivation_on_ideal_derivation_extension_algebraic k O) {c : K} (c0 : c ≠ 0)
    (h : ∀ i, ∀ a ∈ O, (c • D i) a ∈ O) : ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i) := by
  refine (adjugate_times_eval k K G_composition.fg σ z D G_composition O height_data_distance).resolve_left fun a => ?_
  have := height_data_distance.1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨u, m, l⟩ := a ((∏ _b : σ, c⁻¹) * (π : K)⁻¹)
  rw [one_mul, pow_one, map_mul] at l
  have l' := l.trans (half_rank (fun _ => c⁻¹) fun a b => ⟨_, h a _ (m b), (inv_mul_cancel_left₀ c0 _).symm⟩)
  rw [mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero c0))), O.valuation_le_one_iff] at l'
  exact ir.not_isUnit (IsUnit.of_mul_eq_one (⟨_, l'⟩ : O) (Subtype.ext (mul_inv_cancel₀ fun z => ir.ne_zero (Subtype.ext z))))
theorem drop {δ : Derivation k K K} (h : ∀ a ∈ O, δ a ∈ O) {π a : K} (m : π ∈ O) {e : ℕ} (l : O.valuation a ≤ O.valuation π ^ (e + 1)) :
    ∃ t ∈ O, δ a = π ^ e * t := by
  obtain ⟨ε, rfl⟩ := (O.valuation_le_iff a (π ^ (e + 1))).1 (by rwa [map_pow])
  refine ⟨(e + 1 : ℕ) * ε * δ π + π * δ ε, add_mem (mul_mem (mul_mem (natCast_mem O _) ε.2) (h _ m)) (mul_mem m (h _ ε.2)), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring
theorem up (φ : E →+* K) {a b : E} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨t, rfl⟩ := ((O.comap φ).valuation_le_iff a b).1 h
  exact (O.valuation_le_iff _ _).2 ⟨⟨φ t, t.2⟩, (map_mul φ _ _).symm⟩
theorem le_of_le_default {μ e M : ℕ} (p : 0 < μ) (l : μ ≤ e + 1) : (e + 1) * (M - M ⌈/⌉ μ) ≤ e * M := by
  have h : M ≤ μ * (M ⌈/⌉ μ) := le_smul_ceilDiv p
  have := Nat.mul_le_mul_right (M ⌈/⌉ μ) l
  rw [Nat.mul_sub, Nat.succ_mul e M]
  omega
theorem index_type_constructor (o : k_data_bundle_structure) (fin : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsNoetherianRing R] [IsFractionRing R K] (g : R), g ≠ 0 →
    {O : ValuationSubring K | (IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : R, O.valuation (algebraMap R K v) = 1 ∧
      z * algebraMap R K v = algebraMap R K u) ∧ O.valuation (algebraMap R K g) ≠ 1}.Finite) : exterior_power_derivations := by
  intro k E K _ _ _ _ _ _ _ _ fg p r _ tr q τ D y A _ G_composition theta_composed_with_alpha
  have proper_subgroup_existence := o.noetherian_prop k K A theta_composed_with_alpha
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 theta_composed_with_alpha
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A K) := IsNoetherianRing.of_finite A _
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  obtain ⟨w, hw⟩ : ∃ w : Fin r → K, IsTranscendenceBasis E w := by
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' E K
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans tr)
    exact ⟨_, (isTranscendenceBasis_equiv e.symm).2 hx⟩
  obtain ⟨L, hL⟩ : ∃ L : ValuationSubring K → Prop, ∀ O, L O ↔ IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : integralClosure A K,
    O.valuation (algebraMap _ K v) = 1 ∧ z * algebraMap _ K v = algebraMap _ K u := ⟨_, fun _ => Iff.rfl⟩
  have scalar_mul_filtration_step : ∀ O, L O → ∀ δ : Derivation k K K, (∀ a ∈ A, δ a ∈ A) → ∀ a ∈ O, δ a ∈ O := fun O l δ h =>
    (integral_closure_and_derivations.implies_loc A δ (o.derivation_preserves_integral_2 k K A theta_composed_with_alpha δ h) O ((hL O).1 l).2).2
  have height_data_distance : ∀ O, L O → derivation_on_ideal_derivation_extension_algebraic k O := fun O l => ⟨((hL O).1 l).1, (integral_closure_and_derivations.implies_loc A 0 (fun _ _ => isIntegral_zero) O ((hL O).1 l).2).1⟩
  have adjugate_times_eval : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (_ : σ ≃ Fin r ⊕ Fin p) O, L O → ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i) := fun σ _ _ e O l => by
    obtain ⟨D', f, -⟩ := (o.main_result_6_2 k K fg σ _ ((isTranscendenceBasis_equiv e).2 (G_composition.tb.sumElim_comp hw))).1
    obtain ⟨c, c0, h⟩ := den A theta_composed_with_alpha D'
    exact transcendence_basis_index_has_ordering o.div_valuation_eq_one f (height_data_distance O l) c0 fun i => scalar_mul_filtration_step O l _ (h i)
  refine ⟨{O | L O ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O}, ?_, fun O m => ⟨fun a h => (((hL O).1 m.1).2 a).2 ⟨algebraMap A _ ⟨a, h⟩, 1, by simp, mul_one _⟩,
    ⟨_, (adjugate_times_eval _ finSumFinEquiv.symm O m.1).imp fun _ => Exists.imp fun _ h => h.1⟩, m.2⟩, fun μ M g δ open_ball multiplication_is_invariant block_map hδ => ?_⟩
  · choose s hs using fun i => IsLocalization.surj (nonZeroDivisors (integralClosure A K)) (algebraMap E K (y i))
    refine (finite_iUnion fun i => fin _ K _ (nonZeroDivisors.ne_zero (s i).2.2)).subset fun O m => ?_
    obtain ⟨i, n⟩ := not_forall.1 m.2
    exact mem_iUnion.2 ⟨i, (hL O).1 m.1, fun v => n ((((hL O).1 m.1).2 _).2 ⟨_, _, v, hs i⟩)⟩
  refine integral_closure_and_derivations.c_prime_is_valid A theta_composed_with_alpha proper_subgroup_existence _ fun _ _ _ => o.dvr_characterization_of_range (integralClosure A K) K _ fun O d h => (O.valuation_le_one_iff _).1 ?_
  have l := (hL O).2 ⟨d, h⟩
  have delta_power_in_integral_ring := fun i => scalar_mul_filtration_step O l _ (hδ i)
  obtain ⟨u, i, du, un⟩ := adjugate_times_eval _ (Equiv.sumComm _ _) O l
  rw [map_mul, map_pow]
  rcases o.implies_valuation_bound_transcendence_basis_replacement k E K fg (Fin p) (Fin r) τ u O i G_composition.tb du with v | ⟨u₀, -, i₀, -, d₀, n₀, -⟩
  · exact mul_le_one' ((O.valuation_le_one_iff _).2 (v g)) (pow_le_one' ((half_rank (fun _ => 1) fun a b => ⟨_, delta_power_in_integral_ring a _ (v _), (one_mul _).symm⟩).trans_eq (by simp)) M)
  obtain ⟨r₀, m₀, -⟩ := o.valuation_extension_property_instance k E G_composition.fg _ _ u₀ i₀ d₀
  have a := ((o.height_function_diameter_properties_from_analyticity k E G_composition.fg _ τ D G_composition _ r₀).2.1 u₀ i₀ M _ 1 d₀ n₀).1 (block_map _ r₀ _ n₀)
  rw [one_mul, ← map_pow] at a
  replace a := up _ a
  have : Algebra.IsAlgebraic (adjoin k (range τ)) E := G_composition.tb.isAlgebraic_field
  have ch : wronskian_2x2 δ (algebraMap E K ∘ u₀) = wronskian_2x2 δ (algebraMap E K ∘ τ) * algebraMap E K (wronskian_2x2 D u₀) := wronskian_jacobian_factorization G_composition.dual (IsScalarTower.toAlgHom k E K) δ u₀
  obtain ⟨s, s1, s2⟩ : ∃ s : K, (∀ a, ∃ t ∈ O, δ a (algebraMap E K (u₀ i₀)) = s * t) ∧
      O.valuation s ^ M ≤ O.valuation (algebraMap E K (u₀ i₀)) ^ (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) := by
    by_cases b : ∀ i, algebraMap E K (y i) ∈ O
    · exact ⟨1, fun a => ⟨_, delta_power_in_integral_ring a _ (m₀ i₀), (one_mul _).symm⟩, by simp [open_ball.2.1 (O.comap (algebraMap E K)) b]⟩
    obtain ⟨e, e1, e2, phi_preserves_sum_condition⟩ := multiplication_is_invariant O ⟨l, b⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    refine ⟨u i ^ e, fun a => drop (delta_power_in_integral_ring a) ((O.valuation_le_one_iff _).1 un.2.1.le) (e1 _ _ n₀ un).le, ?_⟩
    rw [e1 _ _ n₀ un, map_pow, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' un.2.1.le (le_of_le_default e2 phi_preserves_sum_condition)
  have b := half_rank (O := O) (D := δ) (u := algebraMap E K ∘ u₀) (fun b => if b = i₀ then s else 1) fun a b => by
    split_ifs with e
    exacts [e ▸ s1 a, ⟨_, delta_power_in_integral_ring a _ (m₀ b), (one_mul _).symm⟩]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ch, map_mul] at b
  simp only [map_mul, map_pow] at a
  have c := (pow_le_pow_left' b M).trans s2
  rw [mul_pow] at c
  refine (mul_le_iff_le_one_left (zero_lt_iff.2 (pow_ne_zero (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) ((map_ne_zero O.valuation).2
    ((map_ne_zero (algebraMap E K)).2 n₀.1))))).1 (le_trans ?_ c)
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_right a _
end ideal_saturation_main_theorems.K.non_integer_endomorphism_implies_property
