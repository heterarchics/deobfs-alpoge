module
public import Proofs.weighted_homogeneous_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private lemma weight_sum_decomposition_gaussian_theta_transformations {g M : ℕ} (d : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →₀ ℕ) :
    Finsupp.weight (weight_homogeneous_pair g M) d = (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_sum_type]
  ext <;> simp [weight_homogeneous_pair, Prod.fst_sum, Prod.snd_sum]

private lemma aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_5 {g M : ℕ}
    {P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ} {j l : ℕ}
    (hP : P.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l)) (s r : ℂ)
    (a b : derivation_rank_kernel_structure g M → ℂ) :
    aeval (Sum.elim (s • a) (r • b)) P = s ^ j * r ^ l * aeval (Sum.elim a b) P := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  rw [weight_sum_decomposition_gaussian_theta_transformations, Prod.mk.injEq] at hw
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw.1, hw.2]
  ring

private abbrev evaluation_point_type_gaussian_theta_transformations (g : ℕ) : Type :=
  (ℂ × ℂ) × ({τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ))

private def eval_linear_map_gaussian_theta_transformations (g M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ →ₗ[ℂ] (evaluation_point_type_gaussian_theta_transformations g → ℂ) :=
  LinearMap.pi fun p => (aeval (Sum.elim (p.1.1 • eval_tau_at_c M p.2.1.1)
    (p.1.2 • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M p.2.1.1 p.2.2 c))).toLinearMap

private lemma eval_linear_map_apply_gaussian_theta_transformations {g M : ℕ}
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (p : evaluation_point_type_gaussian_theta_transformations g) :
    eval_linear_map_gaussian_theta_transformations g M P p = aeval (Sum.elim (p.1.1 • eval_tau_at_c M p.2.1.1)
      (p.1.2 • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M p.2.1.1 p.2.2 c)) P :=
  rfl

private def weighted_homogeneous_scaling_map (g j l : ℕ) :
    ({τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) → ℂ) →ₗ[ℂ] (evaluation_point_type_gaussian_theta_transformations g → ℂ) where
  toFun f p := p.1.1 ^ j * p.1.2 ^ l * f p.2
  map_add' f f' := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def double_weighted_homogeneous_component (g M : ℕ) (j_invariant_like : ℕ × ℕ) : Submodule ℂ (evaluation_point_type_gaussian_theta_transformations g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (weight_homogeneous_pair g M) j_invariant_like).map (eval_linear_map_gaussian_theta_transformations g M)

private lemma rank_bound_polynomial_growth (hB : weighted_homogeneous_linear_independence_bound) (g M : ℕ) :
    ∃ K : ℝ, ∀ j l : ℕ, Module.rank ℂ (double_weighted_homogeneous_component g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)⌋₊ : ℕ) : Cardinal) := by
  classical
  obtain ⟨K, hK⟩ := hB g M
  refine ⟨K, fun j l => rank_le fun s hs => ?_⟩
  have hpre : ∀ i : s, ∃ P ∈ weightedHomogeneousSubmodule ℂ (weight_homogeneous_pair g M) (j, l),
      eval_linear_map_gaussian_theta_transformations g M P = ((i : double_weighted_homogeneous_component g M (j, l)) : _) :=
    fun i => Submodule.mem_map.mp (i : double_weighted_homogeneous_component g M (j, l)).2
  choose P p_mem_prime hP using hpre
  have h_injective : Function.Injective P := by
    intro a b hab
    have h2 := congrArg (eval_linear_map_gaussian_theta_transformations g M) hab
    rw [hP, hP] at h2
    exact Subtype.ext (Subtype.ext h2)
  have homogeneous_scaling_identity : ∀ i : s, weighted_homogeneous_scaling_map g j l
      (fun p => aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) (P i)) =
        ((i : double_weighted_homogeneous_component g M (j, l)) : _) := by
    intro i
    rw [← hP i]
    funext p
    simp only [weighted_homogeneous_scaling_map, LinearMap.coe_mk, AddHom.coe_mk, eval_linear_map_apply_gaussian_theta_transformations, evaluation_map_gaussian_theta_transformations_2]
    rw [aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_5
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mp (p_mem_prime i))]
  have lin_ind_over_complex : LinearIndependent ℂ
      (fun i : s => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) =>
        aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) (P i)) := by
    apply LinearIndependent.of_comp (weighted_homogeneous_scaling_map g j l)
    have := hs.map' (double_weighted_homogeneous_component g M (j, l)).subtype (Submodule.ker_subtype _)
    convert this using 1
    funext i
    exact homogeneous_scaling_identity i
  let t := Finset.univ.image P
  let e : s ≃ t := Equiv.ofBijective
    (fun i => ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩)
    ⟨fun a b h => h_injective (congrArg Subtype.val h), fun G => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp G.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have lin_indep_3 : LinearIndependent ℂ
      (fun G : t => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) =>
        aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) G.1) :=
    (linearIndependent_equiv e).mp lin_ind_over_complex
  have hhom : ∀ G ∈ t, G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l) := by
    intro G hG
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hG
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (p_mem_prime i)
  have hcard : t.card = s.card := by
    rw [Finset.card_image_of_injective _ h_injective, Finset.card_univ, Fintype.card_coe]
  have hbound := hK j l t hhom lin_indep_3
  rw [hcard] at hbound
  exact Nat.le_floor hbound

private lemma rank_sup_finset_bound {ι V : Type} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (W : ι → Submodule ℂ V) (b : ι → ℕ)
    (h : ∀ j ∈ s, Module.rank ℂ (W j) ≤ (b j : Cardinal)) :
    Module.rank ℂ ↥(s.sup W) ≤ ((∑ j ∈ s, b j : ℕ) : Cardinal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Nat.cast_add]
    exact (Submodule.rank_add_le_rank_add_rank _ _).trans
      (add_le_add (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma eval_poly_in_sup_range {g M E : ℕ}
    {P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ} (hP : P.totalDegree ≤ E) :
    eval_linear_map_gaussian_theta_transformations g M P ∈
      (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (double_weighted_homogeneous_component g M) := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have total_coeff_degree : ∑ c, d (Sum.inl c) + ∑ c, d (Sum.inr c) ≤ E := by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
    omega
  have hjl : (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) ∈
      Finset.range (E + 1) ×ˢ Finset.range (E + 1) := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  refine Finset.le_sup (f := double_weighted_homogeneous_component g M) hjl (Submodule.mem_map.mpr ⟨_, ?_, rfl⟩)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr
    (isWeightedHomogeneous_monomial _ _ _ (weight_sum_decomposition_gaussian_theta_transformations d))

private lemma monomial_products_linear_independent {g M N : ℕ}
    (q : Fin N → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (kernel_nonzero : ∀ R : MvPolynomial (Fin N) ℂ, R ≠ 0 → aeval q R ∉ vanishing_ideal_gaussian_theta_transformations_2 g M) (m : ℕ) :
    LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => eval_linear_map_gaussian_theta_transformations g M (∏ i, q i ^ (α i : ℕ))) := by
  have hmono : LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => (∏ i, X i ^ (α i : ℕ) : MvPolynomial (Fin N) ℂ)) := by
    have hinj : Function.Injective
        (fun α : Fin N → Fin (m + 1) => Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) := by
      intro a b h
      funext i
      exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
    convert (basisMonomials (Fin N) ℂ).linearIndependent.comp _ hinj using 1
    funext α
    simp only [Function.comp_apply, coe_basisMonomials, monomial_eq, C_1, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [Fintype.linearIndependent_iff] at hmono ⊢
  intro c hc α
  refine hmono c ?_ α
  by_contra hR
  apply kernel_nonzero _ hR
  rw [vanishing_ideal_gaussian_theta_transformations_2, mem_vanishingIdeal_iff]
  rintro x ⟨τ, hτ, z, s, r, rfl⟩
  have h := congrFun hc ((s, r), (⟨τ, hτ⟩, z))
  simpa [eval_linear_map_apply_gaussian_theta_transformations, map_sum, map_prod, map_pow, aeval_X] using h

private lemma product_total_degree_bound_gaussian_theta_transformations {σ : Type} {N e m : ℕ} (q : Fin N → MvPolynomial σ ℂ)
    (hq : ∀ i, (q i).totalDegree ≤ e) (α : Fin N → Fin (m + 1)) :
    (∏ i, q i ^ (α i : ℕ)).totalDegree ≤ N * e * m := by
  calc (∏ i, q i ^ (α i : ℕ)).totalDegree
      ≤ ∑ i, (q i ^ (α i : ℕ)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, (α i : ℕ) * (q i).totalDegree := Finset.sum_le_sum fun i _ => totalDegree_pow _ _
    _ ≤ ∑ _i : Fin N, m * e :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.lt_succ_iff.mp (α i).2) (hq i)
    _ = N * e * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private lemma real_power_inequality_gaussian_theta_transformations {C : ℝ} {m : ℕ} (n : ℕ) (hm : C < m) (hm1 : 1 ≤ m) :
    C * (m : ℝ) ^ (n + 1) < ((m : ℝ) + 1) ^ (n + 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc C * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
        mul_lt_mul_of_pos_right hm (pow_pos hm0 _)
    _ = (m : ℝ) ^ (n + 2) := by ring
    _ < ((m : ℝ) + 1) ^ (n + 2) := pow_lt_pow_left₀ (by linarith) hm0.le (by omega)

private lemma rank_bound_contradiction {g M n : ℕ}
    (q : Fin (n + 3) → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (kernel_nonzero : ∀ R : MvPolynomial (Fin (n + 3)) ℂ, R ≠ 0 → aeval q R ∉ vanishing_ideal_gaussian_theta_transformations_2 g M) (K : ℝ)
    (hK : ∀ j l : ℕ, Module.rank ℂ (double_weighted_homogeneous_component g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ n⌋₊ : ℕ) : Cardinal)) : False := by
  set e : ℕ := 1 + ∑ i, (q i).totalDegree with he
  have h_approx_3 : ∀ i, (q i).totalDegree ≤ e := fun i => by
    have := Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set C : ℝ := (1 + max K 0) * (4 * ((n : ℝ) + 3) * e) ^ (n + 2) with hC
  set m : ℕ := ⌈C⌉₊ + 1 with hm
  set E : ℕ := (n + 3) * e * m with hE
  set S := (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (double_weighted_homogeneous_component g M) with hS'
  have hmem : ∀ α : Fin (n + 3) → Fin (m + 1), eval_linear_map_gaussian_theta_transformations g M (∏ i, q i ^ (α i : ℕ)) ∈ S :=
    fun α => eval_poly_in_sup_range (product_total_degree_bound_gaussian_theta_transformations q h_approx_3 α)
  have hli := monomial_products_linear_independent q kernel_nonzero m
  have hcard : (((m + 1) ^ (n + 3) : ℕ) : Cardinal) ≤ Module.rank ℂ S := by
    have h_ring_extension : LinearIndependent ℂ (fun α => (⟨_, hmem α⟩ : S)) :=
      LinearIndependent.of_comp S.subtype hli
    have := h_ring_extension.cardinal_le_rank
    simpa [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin] using this
  let b : ℕ × ℕ → ℕ := fun j_invariant_like => ⌊K * ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ^ n⌋₊
  have hrank := rank_sup_finset_bound (Finset.range (E + 1) ×ˢ Finset.range (E + 1))
    (double_weighted_homogeneous_component g M) b fun j_invariant_like _ => hK j_invariant_like.1 j_invariant_like.2
  have logHeight_nat_bound : (m + 1) ^ (n + 3) ≤ ∑ j_invariant_like ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b j_invariant_like :=
    Nat.cast_le.mp (hcard.trans hrank)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hb : ∀ j_invariant_like ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
      (b j_invariant_like : ℝ) ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := by
    intro j_invariant_like hjl
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hjl
    have h_j_le_e : ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ≤ 2 * (E : ℝ) + 2 := by
      have := Finset.mem_range.mp h1
      have := Finset.mem_range.mp h2
      have : j_invariant_like.1 + j_invariant_like.2 + 1 ≤ 2 * E + 2 := by omega
      exact_mod_cast this
    have house_pow_le_pow_house : ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ^ n ≤ (2 * (E : ℝ) + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) h_j_le_e n
    rcases le_or_gt (K * ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ^ n) 0 with hneg | hpos
    · simp only [b]
      rw [Nat.floor_of_nonpos hneg, Nat.cast_zero]
      positivity
    · calc (b j_invariant_like : ℝ) ≤ K * ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ^ n := Nat.floor_le hpos.le
        _ ≤ max K 0 * ((j_invariant_like.1 + j_invariant_like.2 + 1 : ℕ) : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := mul_le_mul_of_nonneg_left house_pow_le_pow_house hK0
  have hm1 : 1 ≤ m := by omega
  have he1 : 1 ≤ e := by omega
  have implies_euclidean_plane : 2 * (E : ℝ) + 2 ≤ 4 * ((n : ℝ) + 3) * e * m := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 3) * e * m := by
      have : 1 ≤ (n + 3) * e * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have h2 : (E : ℝ) = ((n : ℝ) + 3) * e * m := by simp [hE]
    linarith
  have hsum : ((∑ j_invariant_like ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b j_invariant_like : ℕ) : ℝ) ≤
      C * (m : ℝ) ^ (n + 2) := by
    push_cast
    calc ∑ j_invariant_like ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), (b j_invariant_like : ℝ)
        ≤ ∑ x_sum_index ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
            max K 0 * (2 * (E : ℝ) + 2) ^ n := Finset.sum_le_sum hb
      _ = ((E : ℝ) + 1) * ((E : ℝ) + 1) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          have h_e_eq_zero : (0 : ℝ) ≤ E := E.cast_nonneg
          have h_idempotent : ((E : ℝ) + 1) * ((E : ℝ) + 1) ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h_idempotent (mul_nonneg hK0 (pow_nonneg (by linarith) _))
      _ = max K 0 * (2 * (E : ℝ) + 2) ^ (n + 2) := by ring
      _ ≤ (1 + max K 0) * (4 * ((n : ℝ) + 3) * e * m) ^ (n + 2) := by
          have h_e_eq_zero : (0 : ℝ) ≤ E := E.cast_nonneg
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) implies_euclidean_plane _)
            (pow_nonneg (by linarith) _) (by linarith)
      _ = C * (m : ℝ) ^ (n + 2) := by rw [hC, mul_pow]; ring
  have index_membership : C < m := by
    rw [hm]
    push_cast
    linarith [Nat.le_ceil C]
  have hlt := real_power_inequality_gaussian_theta_transformations (n + 1) index_membership hm1
  have finrank_eq_3 : ((m : ℝ) + 1) ^ (n + 3) ≤
      ((∑ j_invariant_like ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b j_invariant_like : ℕ) : ℝ) := by
    exact_mod_cast logHeight_nat_bound
  linarith

theorem weighted_homogeneous_bound_implies_ideal_generation : implies_gaussian_theta_transformations_3 := by
  intro hB g M q
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨K, hK⟩ := rank_bound_polynomial_growth hB g M
  exact rank_bound_contradiction q kernel_nonzero K hK

end bounded_height_framework_2.gaussian_theta_transformations
