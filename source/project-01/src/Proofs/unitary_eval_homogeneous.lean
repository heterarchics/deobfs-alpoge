module
public import Proofs.character_variety_prime_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Module

variable {g M : ℕ}

private abbrev unitary_matrix_subtype (g : ℕ) : Type := {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}

private def evaluation_pair (M : ℕ) (p : ℂ × unitary_matrix_subtype g) : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => p.1 * theta_series_zero_linear_term M p.2.1 c)
    (fun f => p.1 ^ dimension_formula_g g * extended_frame_determinant M p.2.1 f)

private def eval_map_to_param_functions (g M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ →ₗ[ℂ] (ℂ × unitary_matrix_subtype g → ℂ) :=
  LinearMap.pi fun p => (aeval (evaluation_pair M p)).toLinearMap

private def eval_map_to_matrix_functions (g M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ →ₗ[ℂ] (unitary_matrix_subtype g → ℂ) :=
  LinearMap.pi fun τ => (aeval (combined_theta_on_sum_type M τ.1)).toLinearMap

private def scalar_power_scaling_map (g k : ℕ) : (unitary_matrix_subtype g → ℂ) →ₗ[ℂ] (ℂ × unitary_matrix_subtype g → ℂ) :=
  LinearMap.pi fun p => p.1 ^ k • LinearMap.proj p.2

private def weighted_homogeneous_independence_bound_gaussian_theta_transformations_2 (g M : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
    (∀ G ∈ s, G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
      aeval (combined_theta_on_sum_type M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

private lemma eval_pair_factorization (M : ℕ) (p : ℂ × unitary_matrix_subtype g) :
    evaluation_pair M p = fun x => p.1 ^ multiplicity_on_sum_type g M x * combined_theta_on_sum_type M p.2.1 x := by
  funext x
  cases x <;> simp [evaluation_pair, multiplicity_on_sum_type, combined_theta_on_sum_type]

private lemma weight_nonzero_gaussian_theta_transformations_2 (x : derivation_rank_kernel_structure g M ⊕ Frame g M) :
    multiplicity_on_sum_type g M x ≠ 0 := by
  cases x <;> simp [multiplicity_on_sum_type, dimension_formula_g]

private lemma weight_upper_bound_gaussian_theta_transformations (x : derivation_rank_kernel_structure g M ⊕ Frame g M) :
    multiplicity_on_sum_type g M x ≤ dimension_formula_g g := by
  rcases x with x | x
  · simp only [multiplicity_on_sum_type, Sum.elim_inl, dimension_formula_g]
    omega
  · simp [multiplicity_on_sum_type]

private lemma aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_3 {σ : Type*} {w : σ → ℕ}
    {G : MvPolynomial σ ℂ} {k : ℕ} (hG : G.IsWeightedHomogeneous w k) (s : ℂ) (v : σ → ℂ) :
    aeval (fun i => s ^ w i * v i) G = s ^ k * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.1 hd)
  calc G.coeff d * ∏ i ∈ d.support, (s ^ w i * v i) ^ d i
      = G.coeff d * ((∏ i ∈ d.support, s ^ (d i * w i)) * ∏ i ∈ d.support, v i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (w i)]
    _ = s ^ k * (G.coeff d * ∏ i ∈ d.support, v i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← hw, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        ring

private lemma eval_map_commutation {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k) :
    eval_map_to_param_functions g M G = scalar_power_scaling_map g k (eval_map_to_matrix_functions g M G) := by
  funext p
  change aeval (evaluation_pair M p) G = p.1 ^ k * aeval (combined_theta_on_sum_type M p.2.1) G
  rw [eval_pair_factorization]
  exact aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_3 hG _ _

private lemma card_bound_weighted_homogeneous_linear_independent {K : ℝ} (hK : weighted_homogeneous_independence_bound_gaussian_theta_transformations_2 g M K) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (multiplicity_on_sum_type g M) k)
    (hli : LinearIndependent ℂ (eval_map_to_matrix_functions g M ∘ G)) :
    (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  have hinj : Function.Injective G := hli.injective.of_comp
  have hcard : (Finset.univ.image G).card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hon : LinearIndepOn ℂ (eval_map_to_matrix_functions g M) (Set.range G) := by
    have h := (linearIndepOn_univ_iff.2 hli).image_of_comp G (eval_map_to_matrix_functions g M)
    rwa [Set.image_univ] at h
  have h_set_eq_singleton : ((Finset.univ.image G : Finset _) : Set _) = Set.range G := by simp
  rw [← h_set_eq_singleton] at hon
  rw [← hcard]
  refine hK k hk _ ?_ hon
  intro G' hG'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG'
  exact hG i

private def weighted_homogeneous_image_submodule (g M k : ℕ) : Submodule ℂ (ℂ × unitary_matrix_subtype g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (multiplicity_on_sum_type g M) k).map (eval_map_to_param_functions g M)

private lemma rank_degree_zero_image_submodule : Module.rank ℂ (weighted_homogeneous_image_submodule g M 0) ≤ (1 : ℕ) := by
  have hle : weighted_homogeneous_image_submodule g M 0 ≤ ℂ ∙ (fun _ => 1 : ℂ × unitary_matrix_subtype g → ℂ) := by
    rintro _ ⟨G, hG, rfl⟩
    have hG' : G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) 0 :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).1 hG
    have hC := hG'.weightedHomogeneousComponent_same
    rw [weightedHomogeneousComponent_zero (hw := weight_nonzero_gaussian_theta_transformations_2)] at hC
    refine Submodule.mem_span_singleton.2 ⟨G.coeff 0, ?_⟩
    rw [← hC]
    funext p
    simp [eval_map_to_param_functions]
  calc Module.rank ℂ (weighted_homogeneous_image_submodule g M 0)
      ≤ Module.rank ℂ (ℂ ∙ (fun _ => 1 : ℂ × unitary_matrix_subtype g → ℂ)) := Submodule.rank_mono hle
    _ ≤ (1 : ℕ) := by simpa using rank_span_le ({fun _ => 1} : Set (ℂ × unitary_matrix_subtype g → ℂ))

private lemma rank_degree_k_image_submodule_bound {K : ℝ} (hK : weighted_homogeneous_independence_bound_gaussian_theta_transformations_2 g M K) {k : ℕ} (hk : 1 ≤ k) :
    Module.rank ℂ (weighted_homogeneous_image_submodule g M k) ≤ (⌊K * (k : ℝ) ^ (g * (g + 1) / 2)⌋₊ : ℕ) := by
  refine rank_le fun s hs => ?_
  have hmem : ∀ v : s, ∃ G, G ∈ weightedHomogeneousSubmodule ℂ (multiplicity_on_sum_type g M) k ∧
      eval_map_to_param_functions g M G = ((v : weighted_homogeneous_image_submodule g M k) : ℂ × unitary_matrix_subtype g → ℂ) :=
    fun v => Submodule.mem_map.1 (v : weighted_homogeneous_image_submodule g M k).2
  choose G h_g_le_k h_group using hmem
  have hhom : ∀ v, (G v).IsWeightedHomogeneous (multiplicity_on_sum_type g M) k :=
    fun v => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h_g_le_k v)
  have hli : LinearIndependent ℂ (eval_map_to_matrix_functions g M ∘ G) := by
    refine LinearIndependent.of_comp (scalar_power_scaling_map g k) ?_
    have hcomp : (scalar_power_scaling_map g k ∘ eval_map_to_matrix_functions g M ∘ G) =
        (weighted_homogeneous_image_submodule g M k).subtype ∘ fun v : s => (v : weighted_homogeneous_image_submodule g M k) := by
      funext v
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [← eval_map_commutation (hhom v), h_group v]
    rw [hcomp]
    exact hs.map' _ (Submodule.ker_subtype _)
  have h := card_bound_weighted_homogeneous_linear_independent hK hk G hhom hli
  simp only [Fintype.card_coe] at h
  exact Nat.le_floor h

private lemma rank_bound_implies_finite_dimensional {V : Submodule ℂ (ℂ × unitary_matrix_subtype g → ℂ)} {b : ℕ}
    (h : Module.rank ℂ V ≤ b) : FiniteDimensional ℂ V ∧ finrank ℂ V ≤ b :=
  ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0)),
    Module.finrank_le_of_rank_le h⟩

private def cumulative_weighted_homogeneous_submodule (g M : ℕ) : ℕ → Submodule ℂ (ℂ × unitary_matrix_subtype g → ℂ)
  | 0 => weighted_homogeneous_image_submodule g M 0
  | L + 1 => cumulative_weighted_homogeneous_submodule g M L ⊔ weighted_homogeneous_image_submodule g M (L + 1)

private lemma degree_k_in_cumulative_submodule {k L : ℕ} (h : k ≤ L) : weighted_homogeneous_image_submodule g M k ≤ cumulative_weighted_homogeneous_submodule g M L := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ L ih =>
    rcases Nat.lt_or_ge k (L + 1) with hk | hk
    · exact (ih (by omega)).trans le_sup_left
    · obtain rfl : k = L + 1 := by omega
      exact le_sup_right

private lemma cumulative_submodule_finite_dimensional_bound {K : ℝ} (hK : weighted_homogeneous_independence_bound_gaussian_theta_transformations_2 g M K) (hK0 : 0 ≤ K) (L : ℕ) :
    FiniteDimensional ℂ (cumulative_weighted_homogeneous_submodule g M L) ∧
      (finrank ℂ (cumulative_weighted_homogeneous_submodule g M L) : ℝ) ≤ 1 + K * (L : ℝ) ^ (g * (g + 1) / 2 + 1) := by
  set n := g * (g + 1) / 2
  induction L with
  | zero =>
    obtain ⟨h1, h2⟩ := rank_bound_implies_finite_dimensional (rank_degree_zero_image_submodule (g := g) (M := M))
    refine ⟨h1, ?_⟩
    change (finrank ℂ (weighted_homogeneous_image_submodule g M 0) : ℝ) ≤ 1 + K * ((0 : ℕ) : ℝ) ^ (n + 1)
    have h3 : (finrank ℂ (weighted_homogeneous_image_submodule g M 0) : ℝ) ≤ 1 := by exact_mod_cast h2
    simpa using h3
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih
    obtain ⟨hf', hb'⟩ := rank_bound_implies_finite_dimensional (rank_degree_k_image_submodule_bound hK (k := L + 1) (by omega))
    have hfl := Nat.floor_le (a := K * ((L + 1 : ℕ) : ℝ) ^ n) (by positivity)
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (cumulative_weighted_homogeneous_submodule g M L)
      (weighted_homogeneous_image_submodule g M (L + 1))
    refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
    change (finrank ℂ ↥(cumulative_weighted_homogeneous_submodule g M L ⊔ weighted_homogeneous_image_submodule g M (L + 1)) : ℝ) ≤ _
    have hcast : (finrank ℂ ↥(cumulative_weighted_homogeneous_submodule g M L ⊔ weighted_homogeneous_image_submodule g M (L + 1)) : ℝ) ≤
        (finrank ℂ (cumulative_weighted_homogeneous_submodule g M L) : ℝ) + (finrank ℂ (weighted_homogeneous_image_submodule g M (L + 1)) : ℝ) := by
      exact_mod_cast hsum
    have subadditivity_result : (finrank ℂ (weighted_homogeneous_image_submodule g M (L + 1)) : ℝ) ≤ K * ((L : ℝ) + 1) ^ n := by
      have h4 : (finrank ℂ (weighted_homogeneous_image_submodule g M (L + 1)) : ℝ) ≤
          (⌊K * ((L + 1 : ℕ) : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hb'
      push_cast at h4 hfl
      linarith
    have house_pow_le_pow_house : (L : ℝ) ^ n ≤ ((L : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : K * (L : ℝ) ^ (n + 1) ≤ K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left house_pow_le_pow_house (by positivity)) hK0
    have reduction_coordinate_height_dichotomy : K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) + K * ((L : ℝ) + 1) ^ n =
        K * ((L : ℝ) + 1) ^ (n + 1) := by ring
    push_cast
    linarith

private lemma weighted_homogeneous_component_vanishes_above_degree {σ : Type*} {w : σ → ℕ}
    {W k : ℕ} (hw : ∀ i, w i ≤ W) (G : MvPolynomial σ ℂ) (hk : W * G.totalDegree < k) :
    weightedHomogeneousComponent w k G = 0 := by
  refine weightedHomogeneousComponent_eq_zero' k G fun d hd => ?_
  have h1 : Finsupp.weight w d ≤ W * d.sum (fun _ e => e) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right _ (hw i)
  exact ((h1.trans (Nat.mul_le_mul_left W (le_totalDegree hd))).trans_lt hk).ne

private lemma image_in_cumulative_submodule {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ}
    {L : ℕ} (hL : dimension_formula_g g * G.totalDegree ≤ L) : eval_map_to_param_functions g M G ∈ cumulative_weighted_homogeneous_submodule g M L := by
  classical
  have hsupp : (Function.support fun k => weightedHomogeneousComponent (multiplicity_on_sum_type g M) k G)
      ⊆ (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra algebra_map_mem_2
    exact hk (weighted_homogeneous_component_vanishes_above_degree weight_upper_bound_gaussian_theta_transformations G
      (hL.trans_lt (by omega)))
  have hG := sum_weightedHomogeneousComponent (multiplicity_on_sum_type g M) G
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hG
  rw [← hG, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact degree_k_in_cumulative_submodule (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    (Submodule.mem_map_of_mem (weightedHomogeneousComponent_mem _ _ _))

theorem relation_from_conjecture_holds : relation_from_conjecture := by
  classical
  intro hS g M
  obtain ⟨K₀, hK₀⟩ := hS g M
  set n := g * (g + 1) / 2
  intro q
  by_contra kernel_nonzero
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : weighted_homogeneous_independence_bound_gaussian_theta_transformations_2 g M K := fun k hk s hs hli =>
    (hK₀ k hk s hs hli).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have existence_of_differentiable_determinant_function : LinearMap.ker ((eval_map_to_param_functions g M).comp (aeval q).toLinearMap) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun R hR => ?_
    by_contra r_nonneg
    refine kernel_nonzero ⟨R, r_nonneg, ?_⟩
    rw [vanishing_ideal_gaussian_theta_transformations_3, mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    simpa [eval_map_to_param_functions, evaluation_pair] using congr_fun hR (s, ⟨τ, hτ⟩)
  set D := ∑ j, (q j).totalDegree
  set c := dimension_formula_g g * ((n + 2) * D) with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (c : ℝ) ^ (n + 1) < m :=
    ⟨⌈K * (c : ℝ) ^ (n + 1)⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (K * (c : ℝ) ^ (n + 1))]⟩
  let finsupp_of_fin_function : (Fin (n + 2) → Fin (m + 1)) → (Fin (n + 2) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have ineq_bound : Function.Injective finsupp_of_fin_function := by
    intro a b hab
    have h := Finsupp.equivFunOnFinite.symm.injective hab
    funext i
    exact Fin.ext (congr_fun h i)
  have hmono : ∀ a, aeval q (monomial (finsupp_of_fin_function a) (1 : ℂ)) = ∏ i, q i ^ (a i : ℕ) := by
    intro a
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [finsupp_of_fin_function]
  have total_coeff_degree : ∀ a, dimension_formula_g g * (aeval q (monomial (finsupp_of_fin_function a) (1 : ℂ))).totalDegree ≤ c * m := by
    intro a
    rw [hmono]
    have h : (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ (n + 2) * (m * D) := by
      calc (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ ∑ i, (q i ^ (a i : ℕ)).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin (n + 2), m * D := Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (a i).2)
              (Finset.single_le_sum (fun j _ => Nat.zero_le ((q j).totalDegree))
                (Finset.mem_univ i)))
        _ = (n + 2) * (m * D) := by simp
    calc dimension_formula_g g * (∏ i, q i ^ (a i : ℕ)).totalDegree
        ≤ dimension_formula_g g * ((n + 2) * (m * D)) := Nat.mul_le_mul_left _ h
      _ = c * m := by rw [hc]; ring
  obtain ⟨hfin, hbound⟩ := cumulative_submodule_finite_dimensional_bound hK hK0 (c * m)
  let f : (Fin (n + 2) → Fin (m + 1)) → cumulative_weighted_homogeneous_submodule g M (c * m) :=
    fun a => ⟨eval_map_to_param_functions g M (aeval q (monomial (finsupp_of_fin_function a) 1)), image_in_cumulative_submodule (total_coeff_degree a)⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (cumulative_weighted_homogeneous_submodule g M (c * m)).subtype ?_
    have h := ((basisMonomials (Fin (n + 2)) ℂ).linearIndependent.comp finsupp_of_fin_function ineq_bound).map' _ existence_of_differentiable_determinant_function
    convert h using 1
    funext a
    simp [f, coe_basisMonomials]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have finrank_eq_3 : ((m : ℝ) + 1) ^ (n + 2) ≤ 1 + K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at h hbound
    have h' : K * ((c : ℝ) * m) ^ (n + 1) = K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by ring
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h2 : (m : ℝ) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h4 : ((m : ℝ) + 1) ^ (n + 2) = (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) + ((m : ℝ) + 1) ^ (n + 1) :=
    by ring
  have h5 : (m : ℝ) * (m : ℝ) ^ (n + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h2 hm0.le
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
