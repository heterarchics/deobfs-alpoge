import Proofs.flat_ring_idempotent
import Proofs.projective_point_eq

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.main_implication_framework
open MvPolynomial TensorProduct Algebra Algebra.TensorProduct IsLocalRing

theorem etale_separation_local_ring {P B T : Type} [CommRing P] [CommRing B] [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    {g : P →+* B} (hg : g.Etale) (u v : B →+* T) (e : u.comp g = v.comp g) (h : ∀ x, u x - v x ∈
        maximalIdeal T) (b : B) :
    u b = v b := by
  algebraize [g, v.comp g]
  exact DFunLike.congr_fun (FormallyUnramified.ext_of_iInf (R := P) _ (Ideal.iInf_pow_eq_bot_of_isLocalRing _
    (maximalIdeal.isMaximal T).ne_top) (g₁ := ⟨u, DFunLike.congr_fun e⟩) (g₂ := ⟨v, fun _ => rfl⟩)
    fun x => Ideal.Quotient.eq.2 (h x)) b

variable (O : Type) {B : Type} [CommRing O] [IsDedekindDomain O] [CommRing B] [IsDomain B] [Algebra O B]
  [IsStandardSmooth O B]

theorem existence_flat_local_extension (q : Ideal B) [hq : q.IsPrime] [(q.under O).IsMaximal] : ∃ (T : Type) (_ : CommRing T)
    (_ : IsDomain T) (_ : IsLocalRing T) (_ : IsNoetherianRing T) (n : ℕ) (f : MvPolynomial (Fin n) B →+*
        T) (j : B →+* T),
    f.Flat ∧ (idealOfVars _ B).map f ≠ ⊤ ∧ (∀ b, f (C b) - j b ∈ (idealOfVars _ B).map f) ∧
    (∀ b, f (C b) ∈ maximalIdeal T ↔ b ∈ q) ∧ Function.Injective j ∧ (∀ o, j (algebraMap O B o) = f (C
        (algebraMap O B o))) ∧
    ∀ (η : Ideal B) [η.IsPrime] [η.LiesOver (q.under O)], η ≤ q → ∀ s, j s ∈ q.map (f.comp C) → s ∈ η := by
  obtain ⟨n, g', c, hg⟩ := ((RingHom.isStandardSmooth_algebraMap (R := O) (S := B)).2 ‹_›).exists_etale_mvPolynomial
  let g : MvPolynomial (Fin n) O →ₐ[O] B := ⟨g', DFunLike.congr_fun c⟩
  have fl : g'.Flat := by algebraize [g']; exact inferInstanceAs (Module.Flat _ B)
  let Q := q.comap (lmul' (S := B) O)
  let T := Localization.AtPrime Q
  have := IsStandardSmooth.trans O B (B ⊗[O] B)
  have := localization_at_prime_is_domain_valuation_subring_formal_smoothness O Q
  have := FiniteType.isNoetherianRing O (B ⊗[O] B)
  let τ : MvPolynomial (Fin n) B ≃ₐ[B] MvPolynomial (Fin n) B := .ofAlgHom (aeval fun i => X i - C (g (X i)))
    (aeval fun i => X i + C (g (X i))) (by ext1; simp) (by ext1; simp)
  let l := IsScalarTower.toAlgHom O (B ⊗[O] B) T
  let f := (l.toRingHom.comp (map (.id B B) g).toRingHom).comp (τ.trans (algebraTensorAlgEquiv O
      B).symm).toRingEquiv.toRingHom
  have const_in_poly_filtration : ∀ b, f (C b) = l (b ⊗ₜ 1) := fun b => congrArg l
    (((map (.id B B) g).comp (τ.trans (algebraTensorAlgEquiv O B).symm).toAlgHom).commutes b)
  have var_in_poly_filtration : ∀ i, f (X i) = l (1 ⊗ₜ g (X i)) - l (g (X i) ⊗ₜ 1) := fun i => by
    rw [← const_in_poly_filtration, eq_sub_iff_add_eq, ← map_add]
    simp [f, τ]
  have height_max_height_cardinality_instances : ∀ c, l c ∈ maximalIdeal T ↔ lmul' O c ∈ q := IsLocalization.AtPrime.to_map_mem_maximal_iff T Q
  have half_rank : ∀ b, l (1 ⊗ₜ b) - l (b ⊗ₜ 1) ∈ maximalIdeal T := fun b => by rw [← map_sub, height_max_height_cardinality_instances]; simp
  have le : (idealOfVars _ B).map f ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.2
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => show f (X i) ∈ _ from var_in_poly_filtration i ▸ half_rank _))
  have top := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top le
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, n, f, l.comp includeRight,
    (RingHom.Flat.of_bijective (RingEquiv.bijective _)).comp ((RingHom.Flat.tensorProductMap (.id B) fl).comp
      (RingHom.flat_algebraMap_iff.2 inferInstance)), top, fun b => ?_, fun b => by rw [const_in_poly_filtration, height_max_height_cardinality_instances]; simp,
    (injective_iff_map_eq_zero _).2 fun b h => ?_, fun o => by
      rw [const_in_poly_filtration]; exact ((l.comp includeRight).commutes o).trans ((l.comp includeLeft).commutes o).symm, fun
          η _ _ le s h => ?_⟩
  · have v := fun i => Ideal.mem_map_of_mem f (Ideal.subset_span ⟨i, rfl⟩ : X i ∈ idealOfVars _ B)
    simp only [var_in_poly_filtration] at v
    rw [const_in_poly_filtration]
    generalize (idealOfVars _ B).map f = I at top v
    let m := (Ideal.Quotient.mkₐ O I).comp l
    have := Ideal.Quotient.nontrivial_iff.2 top
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    exact Ideal.Quotient.eq.1 (etale_separation_local_ring hg (m.comp includeRight).toRingHom (m.comp includeLeft).toRingHom
      (congrArg AlgHom.toRingHom (algHom_ext (f := (m.comp includeRight).comp g) (g := (m.comp includeLeft).comp g)
        fun i => Ideal.Quotient.eq.2 (v i))) (fun x => map_nonunit (Ideal.Quotient.mk I) _ (half_rank x)) b).symm
  · obtain ⟨u, e⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl T _).1 h
    simpa [show lmul' O u.1 ≠ 0 from fun z => u.2 (show _ ∈ q from z ▸ zero_mem q)] using congrArg (lmul' O) e
  rw [show f.comp C = (algebraMap (B ⊗[O] B) T).comp includeLeftRingHom from RingHom.ext const_in_poly_filtration, ← Ideal.map_map] at h
  obtain ⟨u, u₀, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl T _ _).1 h
  let k := O ⧸ q.under O
  let _ := Ideal.Quotient.field (q.under O)
  let θ : B ⊗[O] B →ₐ[O] (B ⧸ η) ⊗[k] (B ⧸ q) := productMap ((includeRight.restrictScalars O).comp
    (Ideal.Quotient.mkₐ O q)) (includeLeft.comp (Ideal.Quotient.mkₐ O η))
  let μ : (B ⧸ η) ⊗[k] (B ⧸ q) →ₐ[k] B ⧸ q := productMap ⟨Ideal.Quotient.factor le, by rintro ⟨_⟩; rfl⟩ (.id _ _)
  have z : Ideal.Quotient.mk η s • θ u = 0 := by
    have := (Ideal.map_le_iff_le_comap (K := RingHom.ker θ)).2 (fun b m => by
      simp [θ, Ideal.Quotient.eq_zero_iff_mem.2 m]) e
    rw [Algebra.smul_def, mul_comm]
    simpa [θ] using this
  have : Module.Flat k (B ⧸ q) := have := Module.Free.of_divisionRing k (B ⧸ q); .of_free
  have c : (Ideal.Quotient.mkₐ O q).comp (lmul' O) = (μ.restrictScalars O).comp θ := by ext <;> simp [θ, μ]
  exact by_contra fun m => u₀ ((Ideal.Quotient.eq_zero_iff_mem (I := q)).1 ((DFunLike.congr_fun c u).trans
    ((congrArg μ ((Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      (mt Ideal.Quotient.eq_zero_iff_mem.1 m))).right_eq_zero_of_smul z)).trans (map_zero μ))))

def is_constructible_predicate (q : Ideal B) (y : Fin 3 → B) : Prop := ∃ z, sieve_parameter_conditions y z ∧ ∃ i, z i ∉ q

theorem nonvanishing_propagation_valuation_subring_formal_smoothness {a : O} (hΔ : IsUnit (pair_to_fin2 a).Δ) {y : Fin 3 → B} (y₀ : y ≠ 0) (eq : ((pair_to_fin2 a).map (algebraMap O B)).Equation y)
    (gen : ∀ p : Ideal B, p.IsPrime → p.under O = ⊥ → is_constructible_predicate p y) (q : Ideal B) [hq : q.IsPrime] : is_constructible_predicate q y := by
  refine (eq_or_ne _ _).elim (gen q hq) fun ne => ?_
  have max := Ring.DimensionLEOne.maximalOfPrime ne inferInstance
  obtain ⟨π, π₁, π₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ ne max.ne_top 1
  rw [pow_one] at π₁
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 π₁
  obtain ⟨σ, σ₁, σ₂⟩ := SetLike.not_le_iff_exists.1 fun le : A ≤ q.under O => π₂ (by
    rw [pow_succ, pow_one]; exact Ideal.mul_mono_right le (hA.le (Ideal.mem_span_singleton_self π)))
  have π₀ : algebraMap O B π ≠ 0 := fun z => one_ne_zero (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
    (mem_nonZeroDivisors_of_ne_zero fun z : π = 0 => π₂ (z ▸ zero_mem _)) (by simp [Algebra.smul_def, z]))
  obtain ⟨T, _, _, _, _, n, f, j, hf, top, dg, height_max_height_cardinality_instances, j₀, j_surjective, tail_span⟩ := existence_flat_local_extension O q
  have step := @flat_local_bezout_divisibility B T _ _ _ _ _ _ _ f hf top
  have reg := fun (η : Ideal B) (_ : η.IsPrime) s h => truncated_weighted_vector hf η (s := s) h 1 (t := 1)
  have hi : (f.comp C).Flat := (RingHom.flat_algebraMap_iff.2 inferInstance).comp hf
  simp only [← f.comp_apply C, pow_one, one_mul] at dg height_max_height_cardinality_instances j_surjective step reg
  generalize (idealOfVars _ B).map f = I, f.comp C = i at *
  have i₀ : Function.Injective i := (injective_iff_map_eq_zero _).2 fun b h => by_contra fun b₀ => by
    simpa using flat_ring_hom_colon_ideal hi (I := ⊥) (J := ⊥) (fun r m => (mul_eq_zero.1 m).resolve_right b₀) (t := 1) (by simp [h])
  have down : ∀ {b c t}, i b ∣ t * i c → t ∉ q.map i → ∃ s ∉ q, b ∣ s * c := fun {b c t} h m => by_contra fun k => m
    (flat_ring_hom_colon_ideal hi (I := .span {b}) (fun r p => by_contra fun z => k ⟨r, z, Ideal.mem_span_singleton.1 p⟩)
      (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]))
  have int_to_mv_polynomial_map : q.map i ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.2 fun b => (height_max_height_cardinality_instances b).2
  obtain ⟨η, hη⟩ : ∃ η : Ideal B, ∀ b, b ∈ η ↔ i (algebraMap O B π) ∣ i b :=
    ⟨.comap i (.span {_}), fun _ => Ideal.mem_span_singleton⟩
  have sat : ∀ s ∉ q, ∀ b, s * b ∈ η → b ∈ η := fun s m b h => by
    rwa [hη, map_mul, (notMem_maximalIdeal.1 (mt (height_max_height_cardinality_instances s).1 m)).dvd_mul_left, ← hη] at h
  have le : η ≤ q := fun b h => (height_max_height_cardinality_instances b).1 (Ideal.mem_of_dvd _ ((hη b).1 h) ((height_max_height_cardinality_instances _).2 π₁))
  have up : ∀ b ∈ η, ∃ s ∉ q, algebraMap O B π ∣ s * b := fun b h => down (((hη b).1 h).mul_left 1)
    fun m => (maximalIdeal.isMaximal T).isPrime.one_notMem (int_to_mv_polynomial_map m)
  have fiber_ideal_recovery : η.LiesOver (q.under O) := ⟨le_antisymm (fun c m => sat _ σ₂ _ ((hη _).2 (map_dvd i (by
    rw [mul_comm, ← map_mul]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (hA.ge (Ideal.mul_mem_mul m σ₁))))))) (Ideal.comap_mono le)⟩
  have prime : η.IsPrime := ⟨ne_top_of_le_ne_top hq.ne_top le, fun {b c} h => by
    obtain ⟨s, m, d, e⟩ := up _ h
    let _ := Ideal.Quotient.field (q.under O)
    let θ := productMap (IsScalarTower.toAlgHom O (O ⧸ q.under O) (B ⧸ η)) (Ideal.Quotient.mkₐ O η)
    obtain ⟨u, p, r⟩ := split (O ⧸ q.under O) (show (includeRight (s * b) * includeRight c : (O ⧸ q.under
        O) ⊗[O] B) = 0 by
      rw [← map_mul, mul_assoc, e, map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply O (O ⧸ q.under O),
        show algebraMap O (O ⧸ q.under O) π = 0 from Ideal.Quotient.eq_zero_iff_mem.2 π₁, map_zero, zero_mul])
    obtain ⟨v, boolean_component_weight⟩ := Ideal.Quotient.mk_surjective (θ u)
    exact (em' (v ∈ q)).imp (fun z => sat s m b (sat v z _ (Ideal.Quotient.eq_zero_iff_mem.1 (by
      simpa [boolean_component_weight, θ] using congrArg θ p)))) fun z => sat (1 - v) (fun w => hq.one_notMem (by simpa using add_mem w z)) c
        (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [boolean_component_weight, θ] using congrArg θ r))⟩
  obtain ⟨z, par, l, zeta_eval_triple⟩ : is_constructible_predicate η y := by
    obtain ⟨l, h_block_mul_vec⟩ := Function.ne_iff.1 y₀
    obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit ((height_max_height_cardinality_instances _).2 π₁) ((map_ne_zero_iff i i₀).2 h_block_mul_vec)
    suffices ∀ N z, sieve_parameter_conditions y z → ¬ i (algebraMap O B π) ^ N ∣ i (z l) → is_constructible_predicate η y from this _ y (fun _ _ => mul_comm _ _) hN
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      refine fun z p h => by_contra fun k => ?_
      choose s m d using fun t => up (z t) (by_contra fun m => k ⟨z, p, t, m⟩)
      choose w e using fun t => (d t).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ t)) _)
      refine k (ih w (fun t u => mul_left_cancel₀ π₀ ?_) fun c => h ?_)
      · rw [mul_left_comm, mul_left_comm _ (y u), ← e, ← e, mul_left_comm, p, mul_left_comm]
      · rw [← (notMem_maximalIdeal.1 (mt (height_max_height_cardinality_instances _).1 (prod_mem (S := q.primeCompl) fun t _ => m t))).dvd_mul_left,
          ← map_mul, e, map_mul, pow_succ']
        exact mul_dvd_mul_left _ c
  let φ := algebraMap T (FractionRing T)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have cm : ∀ g : B →+* T, ((pair_to_fin2 a).map (algebraMap O B)).map g = pair_to_fin2 (g (algebraMap O B a)) := fun g => by
      ext <;> simp [pair_to_fin2]
  replace hΔ : IsUnit (pair_to_fin2 (i (algebraMap O B a))).Δ := by
    rw [← cm, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]; exact (hΔ.map _).map i
  have pt : ∀ g : B →+* T, Function.Injective g → g (algebraMap O B a) = i (algebraMap O B a) →
      ∃ P : tree_truncation_data (i (algebraMap O B a)) φ, ∀ z, sieve_parameter_conditions y z → z ≠ 0 → P.point = ⟦φ ∘ g ∘ z⟧ := fun g g₀ e => by
    have n : ∀ z : Fin 3 → B, z ≠ 0 → φ ∘ g ∘ z ≠ 0 := fun z h k =>
      h (funext fun t => g₀ (hφ (by simpa using congrFun k t)))
    exact (congruence_one_map_shift hΔ (e ▸ cm g ▸ eq.map g) (n y y₀)).imp fun P h z p z₀ => h.trans ((point_eq_iff_proportional (n y y₀) (n z z₀)).2
      fun t u => by simpa only [map_mul, Function.comp] using congrArg (φ ∘ g) (p t u))
  obtain ⟨P, hP⟩ := pt i i₀ rfl
  obtain ⟨Q, hQ⟩ := pt j j₀ (j_surjective a)
  have nz : ∀ {z : Fin 3 → B} {t} {p : Ideal B}, z t ∉ p → z ≠ 0 := fun h k => h (k ▸ zero_mem _)
  have implies_iterate3 := ne_of_mem_of_not_mem (zero_mem η) zeta_eval_triple
  obtain ⟨w, hw, t, wt⟩ := solution_point_data.sub_2 hφ hΔ (r := ⊥) ⟨_, hQ z par (nz zeta_eval_triple), l, (map_ne_zero_iff j j₀).2 implies_iterate3.symm⟩
    ⟨_, hP z par (nz zeta_eval_triple), l, (map_ne_zero_iff i i₀).2 implies_iterate3.symm⟩
  let J : Ideal T := ⨅ u, Submodule.comap (LinearMap.toSpanSingleton T T (w u)) (Ideal.span {w 1})
  have left_kernel_of_one_minus_eps : ∀ x, x ∈ J ↔ ∀ u, w 1 ∣ x * w u := fun x => by simp [J, Ideal.mem_span_singleton]
  have key : ∀ S : Submonoid B, (∀ p : Ideal B, p.IsPrime → p ≤ q → Disjoint (p : Set B) S → is_constructible_predicate p y) →
      ∃ s ∈ S, ∃ u ∈ J, i s - u ∈ I := fun S h => by_contra fun k => by
    obtain ⟨r, _, r₁, r₂⟩ := (J ⊔ I).exists_le_prime_disjoint (S.map i) (Set.disjoint_left.2 fun x m ⟨s, p, e⟩ =>
      let ⟨u, u₁, v, v₁, c⟩ := Submodule.mem_sup.1 m
      k ⟨s, p, u, u₁, by rwa [e, ← c, add_sub_cancel_left]⟩)
    obtain ⟨z, par, l, zeta_eval_triple⟩ := h (r.comap i) inferInstance (fun b m => (height_max_height_cardinality_instances b).1 (le_maximalIdeal
        Ideal.IsPrime.ne_top' m))
      (Set.disjoint_left.2 fun b m p => Set.disjoint_left.1 r₂ m ⟨b, p, rfl⟩)
    have c := fun u => r₁ (Ideal.mem_sup_right (dg (z u)))
    obtain ⟨v, boolean_component_weight, v₁⟩ := of_target hφ hΔ (hQ z par (nz zeta_eval_triple)) (hP z par (nz zeta_eval_triple)) (fun u => sub_mem_comm_iff.1 (c u)) (i := l)
      fun m => zeta_eval_triple (by simpa using add_mem (c l) m)
    exact v₁ (r₁ (Ideal.mem_sup_left ((left_kernel_of_one_minus_eps _).2 fun u => Dvd.intro_left _ (same_point_implies_proportional hφ boolean_component_weight hw u 1))))
  obtain ⟨_, ⟨N, rfl⟩, u, u₁, sum_problem_instance_parameters⟩ := key (.powers (algebraMap O B π)) fun p _ le d => gen p ‹_› (by_contra fun ne =>
    Set.disjoint_left.1 d (((Ring.DimensionLEOne.maximalOfPrime ne inferInstance).eq_of_le max.ne_top
      (Ideal.comap_mono le)).ge π₁) (Submonoid.mem_powers _))
  obtain ⟨s, s₁, v, v₁, v₂⟩ := key η.primeCompl fun p _ _ d => ⟨z, par, l, fun m => Set.disjoint_left.1 d m zeta_eval_triple⟩
  have w₁ : w 1 ≠ 0 := fun k => (maximalIdeal.isMaximal T).isPrime.one_notMem (sup_le (le_maximalIdeal top)
    ((Ideal.map_mono le).trans int_to_mv_polynomial_map) (reg η prime s s₁ (Ideal.mem_sup_left (by
      rwa [(mul_eq_zero.1 (zero_dvd_iff.1 (k.symm.dvd.trans ((left_kernel_of_one_minus_eps v).1 v₁ t)))).resolve_right wt, sub_zero] at v₂))))
  choose x hx using fun t => step π₀ s₁ (le_antisymm (Ideal.map_le_iff_le_comap.2 fun b m => Ideal.mem_span_singleton.2
    ((hη b).1 m)) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem i ((hη _).2 dvd_rfl)))) w₁
    ((left_kernel_of_one_minus_eps u).1 u₁ t) ((left_kernel_of_one_minus_eps v).1 v₁ t) (map_pow i _ N ▸ sum_problem_instance_parameters) v₂
  obtain ⟨r, r₀, r₁, r₂⟩ := (q.map i).exists_le_prime_disjoint (η.primeCompl.map j)
    (Set.disjoint_left.2 fun _ m ⟨s, p, e⟩ => p (tail_span η le s (e ▸ m)))
  obtain ⟨v, boolean_component_weight, t, witt_vector_iterated_verschiebung⟩ := solution_point_data.sub_2 hφ hΔ (r := r) ⟨_, hQ z par (nz zeta_eval_triple), l, fun m => Set.disjoint_left.1 r₂
      m ⟨_, zeta_eval_triple, rfl⟩⟩
    ⟨x, hw.trans ((congrArg _ (funext fun t => (congrArg φ (hx t)).trans (map_mul φ _ _))).trans
      (WeierstrassCurve.Projective.smul_eq _ ((map_ne_zero_iff φ hφ).2 w₁).isUnit)), 1,
      (mul_eq_left₀ w₁).1 (hx 1).symm ▸ r₀.one_notMem⟩
  rw [sub_sub_cancel] at boolean_component_weight
  choose s m d using fun u => down (Dvd.intro _ ((same_point_implies_proportional hφ (hP y (fun _ _ => mul_comm _ _) y₀) boolean_component_weight t u).trans
    (mul_comm _ _))) fun m => witt_vector_iterated_verschiebung (r₁ m)
  choose x e using fun u => (d u).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ u)) _)
  have s₀ : ∏ u, s u ∉ q := prod_mem (S := q.primeCompl) fun u _ => m u
  have opaque_satisfies_relation_at_tau : y t ≠ 0 := fun k => y₀ (funext fun u => (mul_eq_zero.1 ((e u).trans (by rw [k, zero_mul]))).resolve_left
    (ne_of_mem_of_not_mem (zero_mem q) s₀).symm)
  exact ⟨x, fun u u' => mul_left_cancel₀ opaque_satisfies_relation_at_tau (by rw [mul_left_comm, mul_left_comm _ (y u'), ← e, ← e]; ring), t,
    mul_left_cancel₀ opaque_satisfies_relation_at_tau ((mul_comm _ _).trans (e t)) ▸ s₀⟩

end bounded_height_framework.gaussian_theta_transformations.main_implication_framework
