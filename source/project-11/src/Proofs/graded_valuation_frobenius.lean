import Proofs.witt_vector_factorization_2
import Proofs.frobenius_lift_filtration
import Proofs.degree_shift_injectivity

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem filter_bound_with_weight {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : computable_with_exp_bound K dep} (hP : P ∈ weight_eq_submodule p dep K ω γ) (h : γ ≤ γ') : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hP a ha).le.trans h

private theorem set_membership_monotonicity {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : computable_with_exp_bound K dep} (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hP a ha).trans h

private def extend_degree_to_three_vars (n : ℕ) (v : tree_node_tree_pullback_submodule (const_dep_two n)) : tree_node_tree_pullback_submodule (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem embed_two_into_three_injective (n : ℕ) : Function.Injective (extend_degree_to_three_vars n) := by
  rintro ⟨⟨i, j⟩, boolean_component_weight⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem map_preserves_membership {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) :
    rename_witt_vector_algebra_map p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have hs : (rename_witt_vector_algebra_map p n P).support = Finset.image
      (Finsupp.mapDomain (extend_degree_to_three_vars n)) P.support :=
    support_rename_of_injective (embed_two_into_three_injective n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have total_coeff_degree : field_extension_degree p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (extend_degree_to_three_vars n) b) = field_extension_degree p (1 : Fin 2 → ℝ) b := by
    simp only [field_extension_degree, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : tree_node_tree_pullback_submodule (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * monomial_weight p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [total_coeff_degree]
  exact mem_closed_sublevel_iff.1 hP b hb

private theorem frobenius_on_variable_coeff {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : map_stab p dep K (X l) = X (⟨(l, 0), hl⟩ : tree_node_tree_pullback_submodule dep) ^ p ^ (dep l - 1) := by
  rw [map_stab, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (weighted_degree_support.coeff_of_witt_poly (p := p) (A := K) (⟨(l, 0), hl⟩ : tree_node_tree_pullback_submodule dep))

private theorem frobenius_commutes_with {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g) =
      map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Fin.castSucc g) := by
  have quadratic_form_real_part_nonnegativity : 0 < n := hn
  have h : (rename_witt_vector_algebra_map p n).comp (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      (map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, frobenius_on_variable_coeff i quadratic_form_real_part_nonnegativity, frobenius_on_variable_coeff
        (Fin.castSucc i) quadratic_form_real_part_nonnegativity]
    exact (map_pow (rename_witt_vector_algebra_map p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (extend_degree_to_three_vars n) _))
  exact DFunLike.congr_fun h g

private theorem witt_vector_single_valuation {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (m : ℕ) :
    field_extension_degree p ω (Finsupp.single v m) = m * (ω v.1.1 * monomial_weight p v) := by
  rw [field_extension_degree, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : tree_node_tree_pullback_submodule dep) (c : ℕ) => c • (ω i.1.1 * monomial_weight p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem frobenius_variable_in {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_eq_submodule p (fun _ : Fin 3 => n)
             (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω l) := by
  have quadratic_form_real_part_nonnegativity : 0 < n := hn
  have hb : map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), quadratic_form_real_part_nonnegativity⟩ : tree_node_tree_pullback_submodule (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [frobenius_on_variable_coeff l quadratic_form_real_part_nonnegativity]
    exact X_pow_eq_monomial
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (witt_vector_single_valuation ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem frobenius_bounded_degree_in {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two n)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => filter_bound_with_weight
    (algebra_map_homogeneous_degree_bound (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem submodule_mul_monotone_liouville_witt_cardinality {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem filtered_set_mul_adds_levels {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (computable_with_exp_bound K fun _ : Fin 3 => n)} {a b : ℝ} {N c : computable_with_exp_bound K fun _ : Fin 3 => n}
    (hN : N ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 a * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 b ≤
      M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact submodule_mul_monotone_liouville_witt_cardinality le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem witt_norm_monotone_level {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : witt_vector_family p Unit (computable_with_exp_bound K fun _ : Fin 3 => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => set_membership_monotonicity hx ?_)
  exact_mod_cast h

theorem main_frobenius_nullcone_result (hB : polynomial_divisibility_property_liouville_witt_cardinality) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
        {f : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (rational_in_zmultiples_implies_zero : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 e)
        (h_mem_ideal_2 : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f ∈ ideal_from_degree_bound p c Q)
    (h0 : ∀ I : grid_index_type (const_dep_two n), field_extension_degree p 1 I ≤ c →
      ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence K
          (3 * H) j f) 1,
        rename_witt_vector_algebra_map p n
            (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
          evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K + e))
    (g_nonzero_tau : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H) ∈
      null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence K
          (3 * H) j f) 2 := by
  have h_k_le_d : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have q_exists : ∀ ω : Fin 3 → ℝ, map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H) ∈
      weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact pow_mem_valuation_set_graded_ideal_witt_constructions_4 (mul_mem_valuation_set_graded_ideal_witt_constructions_4 (frobenius_variable_in hn ω 0) (frobenius_variable_in hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), a.totalDegree ≤ 4 * H →
      rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) ⊔
          null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence
              K (3 * H) j f) 1) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    intro a ha
    have hfe : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 δ :=
      algebra_map_homogeneous_degree_bound (fun _ => hn) hf
    have h_deformation := filtration_membership_span_decomposition hQ hfe h_mem_ideal_2
    set c₀ := map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f)) = c₀ * map_stab p (const_dep_two n)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f = B at h_deformation ⊢
    induction h_deformation using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (rename_witt_vector_algebra_map p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (rename_witt_vector_algebra_map p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (rename_witt_vector_algebra_map p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have house_pow_le_pow_house : (X 1 : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : rename_witt_vector_algebra_map p n (c₀ * (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q * A)) =
          rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q)
              * C := by
        rw [hC, ← map_mul (rename_witt_vector_algebra_map p n), hc₀, house_pow_le_pow_house]
        refine congrArg (rename_witt_vector_algebra_map p n) ?_
        simp only [map_mul, map_pow]
        ring
      have h_homomorphism_result : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine map_preserves_membership
            (set_membership_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_bounded_degree_in hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (rename_witt_vector_algebra_map p n
          (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := filtered_set_mul_adds_levels hR h_homomorphism_result
        have h2 : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p
            (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
          submodule_mul_monotone_liouville_witt_cardinality (witt_norm_monotone_level _ (by omega)) fun x hx => set_membership_monotonicity hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact submodule_mul_monotone_liouville_witt_cardinality le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (set_membership_monotonicity h_homomorphism_result ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f δ H rational_in_zmultiples_implies_zero hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            {map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) ⊔
          null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence
              K (3 * H) j f) 1) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    intro w a b ha hb hw
    have hE : map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H) =
        rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f))) +
          map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Fin.castSucc w)) ^ (3 * H) *
            rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) b) := by
      have e1 : map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H) =
          rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [frobenius_commutes_with hn]
        simp
      have e2 : rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X w ^ (3 * H))) =
          map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [frobenius_commutes_with hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) b, map_mul
          (rename_witt_vector_algebra_map p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (submodule_mul_monotone_liouville_witt_cardinality (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (map_preserves_membership (set_membership_monotonicity (frobenius_bounded_degree_in hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine filter_bound_with_weight (q_exists 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine filter_bound_with_weight (q_exists τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add g_nonzero_tau hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence 1 0)) ^
          exponent_sequence K (3 * H) 1 0 = map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence 1 1)) ^
          exponent_sequence K (3 * H) 1 1 = map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
