import Proofs.alg_closed_specialization

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.B.linear_dependence_coefficient_bound
open MvPolynomial
variable {N : ℕ} {J A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]

def exists_nonvanishing_homogeneous (G : J → exponential_map_posdef N B) (a : exponential_map_posdef N B) : Prop := (∃ k, a.IsHomogeneous k) ∧
  (a = 1 ∨ ∃ (p : Fin N → B) (l : Fin N) (t : B), (∀ j, eval p (G j) = 0) ∧ p l * eval p a * t = 1)
def matrix_split_data (G : J → exponential_map_posdef N B) : Prop := ∃ a b, truncation_cone_approximation (gen G) (a * b) ∧ exists_nonvanishing_homogeneous G a ∧ exists_nonvanishing_homogeneous G b

theorem map_composition_algebraic_dependence_independence_maps {C : Type} [CommRing C] (φ : A →+* B) (ψ : B →+* C) (G : J → exponential_map_posdef N A) : span_2 ψ (span_2 φ G) = span_2 (ψ.comp φ) G :=
  funext fun j => map_map φ ψ (G j)
theorem eval_map_iff_aeval (ψ : A →+* B) (p : Fin N → A) (f : exponential_map_posdef N A) : eval (ψ ∘ p) (map ψ f) = ψ (eval p f) := by
  rw [eval_map]
  exact (eval₂_comp_left ψ (RingHom.id A) p f).symm

theorem exists_nonvanishing_homogeneous.map {G : J → exponential_map_posdef N A} {a : exponential_map_posdef N A} (h : exists_nonvanishing_homogeneous G a) (ψ : A →+* B) : exists_nonvanishing_homogeneous (span_2 ψ G) (map ψ a) := by
  obtain ⟨⟨k, hk⟩, h⟩ := h
  refine ⟨⟨k, hk.map ψ⟩, h.imp (fun e => by rw [e, map_one]) ?_⟩
  rintro ⟨p, l, t, h1, h2⟩
  refine ⟨ψ ∘ p, l, ψ t, fun j => (eval_map_iff_aeval ψ p _).trans (by rw [h1, map_zero]), ?_⟩
  rw [eval_map_iff_aeval, Function.comp_apply, ← map_mul, ← map_mul, h2, map_one]

theorem matrix_split_data.map {G : J → exponential_map_posdef N A} (h : matrix_split_data G) (ψ : A →+* B) : matrix_split_data (span_2 ψ G) := by
  obtain ⟨a, b, s, p, q⟩ := h
  refine ⟨_, _, fun l => (s l).imp fun e m => ?_, p.map ψ, q.map ψ⟩
  have : MvPolynomial.map ψ (X l ^ e * (a * b)) ∈ gen (span_2 ψ G) := by
    refine Ideal.mem_comap.1 (Ideal.span_le.2 ?_ m)
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_comap.2 (Ideal.subset_span ⟨j, rfl⟩)
  rwa [map_mul, map_mul, map_pow, map_X] at this

theorem analytic_not {R : Type} [Field R] [Algebra Ω R] {G : J → exponential_map_posdef N Ω} {x : Fin N → R}
    (h : ∀ (f : exponential_map_posdef N Ω) (k : ℕ), f.IsHomogeneous k → (truncation_cone_approximation (gen G) f ↔ aeval x f = 0)) : ¬ matrix_split_data G := by
  have o : ∀ a, exists_nonvanishing_homogeneous G a → aeval x a ≠ 0 := by
    rintro a ⟨⟨k, hk⟩, rfl | ⟨p, l, t, h1, h2⟩⟩ z
    · exact one_ne_zero ((map_one _).symm.trans z)
    · obtain ⟨e, m⟩ := (h a k hk).2 z l
      have : eval p (X l ^ e * a) = 0 := (Ideal.span_le (I := RingHom.ker (eval p))).2 (Set.range_subset_iff.2 h1) m
      have q := left_ne_zero_of_mul_eq_one h2
      rw [map_mul, map_pow, eval_X] at this
      exact mul_ne_zero (pow_ne_zero e (left_ne_zero_of_mul q)) (right_ne_zero_of_mul q) this
  rintro ⟨a, b, s, p, q⟩
  obtain ⟨k, hk⟩ := p.1
  obtain ⟨k', hk'⟩ := q.1
  exact mul_ne_zero (o a p) (o b q) ((map_mul _ a b).symm.trans ((h _ _ (hk.mul hk')).1 s))

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem nonprime_implies_dependence {G : J → exponential_map_posdef N Ω} (h : ∀ f ∈ saturation_2 (gen G), ∀ k, homogeneousComponent k f ∈ saturation_2 (gen G))
    (r : ∀ f, (∀ x, is_pull_family (gen G) (RingHom.id Ω) x → eval x f = 0) → truncation_cone_approximation (gen G) f) (n : ¬ (saturation_2 (gen G)).IsPrime) : matrix_split_data G := by
  have one_le_I1 : exists_nonvanishing_homogeneous G 1 := ⟨⟨0, isHomogeneous_one _ _⟩, .inl rfl⟩
  have o : ∀ a k, IsHomogeneous a k → a ∉ saturation_2 (gen G) → exists_nonvanishing_homogeneous G a := fun a k hk m => by
    obtain ⟨x, ⟨x0, hx⟩, z⟩ : ∃ x, is_pull_family (gen G) (RingHom.id Ω) x ∧ eval x a ≠ 0 := by
      by_contra c
      exact m (r a fun x p => not_not.1 fun q => c ⟨x, p, q⟩)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 x0
    exact ⟨⟨k, hk⟩, .inr ⟨x, l, _, fun j => hx _ (Ideal.subset_span ⟨j, rfl⟩), mul_inv_cancel₀ (mul_ne_zero hl z)⟩⟩
  by_contra c
  refine n (Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem (𝒜 := homogeneousSubmodule (Fin N) Ω) (fun i f m => ?_)
    (fun t => c ⟨1, 1, t.ge (Submodule.mem_top (x := 1 * 1)), one_le_I1, one_le_I1⟩) ?_)
  · exact (decomposition.decompose'_apply f i).symm ▸ h f m i
  · rintro a b ⟨k, hk⟩ ⟨k', hk'⟩ m
    by_contra q
    exact c ⟨a, b, m, o a k hk fun p => q (.inl p), o b k' hk' fun p => q (.inr p)⟩

def set_indicator_representation (Ω : Type) [Field Ω] (P : ∀ (B : Type) [CommRing B], (B →+* Ω) → Prop) : Prop :=
  ∃ Z : Set Ω, Z.Finite ∧ ∀ (B : Type) [CommRing B] (ι : B →+* Ω), Function.Injective ι → Z ⊆ Set.range ι → P B ι

theorem finite_lift_polynomials {I : Type} [Finite I] (f : I → exponential_map_posdef N Ω) : set_indicator_representation Ω fun B _ ι => ∃ g : I → exponential_map_posdef N B, ∀ i, map ι (g i) = f i :=
  ⟨⋃ i, (f i).coeffs, Set.finite_iUnion fun _ => Finset.finite_toSet _, fun _ _ _ _ h => by
    choose g hg using fun i => mem_range_map_iff_coeffs_subset.2 ((Set.subset_iUnion (fun i => ((f i).coeffs : Set Ω)) i).trans h)
    exact ⟨g, hg⟩⟩

theorem exists_nonvanishing_homogeneous.alg_indep_elim {G : J → exponential_map_posdef N Ω} {a : exponential_map_posdef N Ω} (h : exists_nonvanishing_homogeneous G a) : set_indicator_representation Ω fun B _ ι => ∀ (G' : J → exponential_map_posdef N B) a', span_2 ι G' = G → MvPolynomial.map ι a' = a →
    exists_nonvanishing_homogeneous G' a' := by
  obtain ⟨⟨k, hk⟩, rfl | ⟨p, l, t, h1, h2⟩⟩ := h
  · refine ⟨∅, Set.finite_empty, fun B _ ι inj _ G' a' _ e => ?_⟩
    obtain rfl : a' = 1 := map_injective ι inj (e.trans (map_one _).symm)
    exact ⟨⟨0, isHomogeneous_one _ _⟩, .inl rfl⟩
  · refine ⟨insert t (Set.range p), (Set.finite_range p).insert t, ?_⟩
    rintro B _ ι inj z G' a' rfl rfl
    obtain ⟨t, rfl⟩ := z (Set.mem_insert _ _)
    choose p' hp using fun i => z (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    obtain rfl : ι ∘ p' = p := funext hp
    refine ⟨⟨k, hk.of_map inj⟩, .inr ⟨p', l, t, fun j => inj ((eval_map_iff_aeval ι p' _).symm.trans ((h1 j).trans (map_zero ι).symm)), inj ?_⟩⟩
    rw [map_mul, map_mul, ← eval_map_iff_aeval, map_one]
    exact h2

theorem matrix_split_data.alg_indep_elim [Fintype J] {G : J → exponential_map_posdef N Ω} (h : matrix_split_data G) : set_indicator_representation Ω fun B _ ι => ∀ G' : J → exponential_map_posdef N B, span_2 ι G' = G → matrix_split_data G' := by
  obtain ⟨a, b, s, p, q⟩ := h
  choose e he using s
  choose c hc using fun l => Ideal.mem_span_range_iff_exists_fun.1 (he l)
  obtain ⟨bounded_height_and_index, f1, h1⟩ := finite_lift_polynomials (Sum.elim ![a, b] fun u : Fin N × J => c u.1 u.2)
  obtain ⟨flattening_exists, f2, h2⟩ := p.alg_indep_elim
  obtain ⟨factorization_of_derivative, pair_three_eq_not, h3⟩ := q.alg_indep_elim
  refine ⟨bounded_height_and_index ∪ (flattening_exists ∪ factorization_of_derivative), f1.union (f2.union pair_three_eq_not), fun B _ ι inj z G' gb_result => ?_⟩
  obtain ⟨term_one_x, z⟩ := Set.union_subset_iff.1 z
  obtain ⟨total_scale, power_p_minus_one_in_closure⟩ := Set.union_subset_iff.1 z
  obtain ⟨g, hg⟩ := h1 B ι inj term_one_x
  have ga : MvPolynomial.map ι (g (.inl 0)) = a := hg (.inl 0)
  have gb : MvPolynomial.map ι (g (.inl 1)) = b := hg (.inl 1)
  refine ⟨_, _, fun l => ⟨e l, Ideal.mem_span_range_iff_exists_fun.2 ⟨fun j => g (.inr (l, j)), map_injective ι inj ?_⟩⟩,
    h2 B ι inj total_scale G' _ gb_result ga, h3 B ι inj power_p_minus_one_in_closure G' _ gb_result gb⟩
  rw [map_mul, map_mul, map_pow, map_X, ga, gb, ← hc, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) (hg (.inr (l, j))) (congrFun gb_result j))

theorem resolution_transfer_to_subfield [IsDomain A] {E : Type} [Field E] [Algebra A E] [IsFractionRing A E] {Z : Set (AlgebraicClosure E)} (f : Z.Finite) :
    ∃ u : A, u ≠ 0 ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), φ u ≠ 0 → ∃ (B : Type) (_ : CommRing B) (ι : B →+* AlgebraicClosure E)
      (i : A →+* B) (ψ : B →+* k), Function.Injective ι ∧ Z ⊆ Set.range ι ∧ ι.comp i = (algebraMap E _).comp (algebraMap A E) ∧ ψ.comp i = φ := by
  have := f.to_subtype
  obtain ⟨T, param_power, hT⟩ := alg_closed_specialization_extension.spec (Subtype.val : Z → AlgebraicClosure E)
  obtain ⟨⟨u, hu⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) param_power.toFinset
  have u0 := nonZeroDivisors.ne_zero hu
  have u1 : algebraMap A E u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0
  refine ⟨u, u0, fun k _ _ φ p => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Localization.Away u →+* E, j.comp (algebraMap A _) = algebraMap A E := ⟨_, IsLocalization.Away.lift_comp u u1.isUnit⟩
  obtain ⟨φ', hφ⟩ : ∃ j : Localization.Away u →+* k, j.comp (algebraMap A _) = φ := ⟨_, IsLocalization.Away.lift_comp u p.isUnit⟩
  have hj' : ∀ a, j (algebraMap A _ a) = algebraMap A E a := DFunLike.congr_fun hj
  obtain ⟨w, hw⟩ := hT _ j (IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers u) _ j fun x z => by
    rw [IsFractionRing.injective A E ((hj' x).symm.trans (z.trans (map_zero _).symm)), map_zero]) (fun t m => by
    obtain ⟨a, e⟩ := h t (param_power.mem_toFinset.2 m)
    refine ⟨algebraMap A _ a * IsLocalization.Away.invSelf u, mul_left_cancel₀ u1 ?_⟩
    rw [← Algebra.smul_def u t, ← hj', ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, hj']
    exact e) k φ'
  let π := eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp j) (Subtype.val : Z → AlgebraicClosure E)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : π.range →+* k, ∀ P, ψ (π.rangeRestrict P) = eval₂Hom φ' w P :=
    ⟨RingHom.liftOfSurjective _ π.rangeRestrict_surjective ⟨eval₂Hom φ' w, fun P m => hw P (congrArg Subtype.val m)⟩,
      fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
  refine ⟨π.range, inferInstance, π.range.subtype, (π.rangeRestrict.comp C).comp (algebraMap A _), ψ, Subtype.val_injective,
    fun z m => ⟨π.rangeRestrict (X ⟨z, m⟩), eval₂Hom_X' _ _ _⟩, RingHom.ext fun a => ?_, RingHom.ext fun a => ?_⟩
  · exact (eval₂Hom_C _ _ _).trans (congrArg (algebraMap E _) (hj' a))
  · exact (hψ _).trans ((eval₂Hom_C _ _ _).trans (DFunLike.congr_fun hφ a))

theorem density_zero_filter [IsDomain A] [Fintype J] {E : Type} [Field E] [Algebra A E] [IsFractionRing A E] {G : J → exponential_map_posdef N A}
    (h : matrix_split_data (span_2 (algebraMap E (AlgebraicClosure E)) (span_2 (algebraMap A E) G))) :
    local_holds_globally A fun L _ φ => matrix_split_data (span_2 (algebraMap L (AlgebraicClosure L)) (span_2 φ G)) := by
  obtain ⟨Z, f, h⟩ := h.alg_indep_elim
  obtain ⟨u, u0, hu⟩ := resolution_transfer_to_subfield (A := A) f
  refine ⟨u, u0, fun L _ φ p => ?_⟩
  obtain ⟨B, _, ι, i, ψ, inj, z, e, e'⟩ := hu _ ((algebraMap L (AlgebraicClosure L)).comp φ) ((map_ne_zero (algebraMap L _)).2 p)
  have := (h B ι inj z (span_2 i G) (by rw [map_composition_algebraic_dependence_independence_maps, map_composition_algebraic_dependence_independence_maps, e])).map ψ
  rwa [map_composition_algebraic_dependence_independence_maps, e', ← map_composition_algebraic_dependence_independence_maps] at this
end ideal_saturation_main_theorems.B.linear_dependence_coefficient_bound
