module
public import Proofs.coprime_factorization_bounds
public import Proofs.witt_truncation_properties
public import Proofs.frobenius_lift_filtration
import Proofs.degree_shift_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem submodule_product_monotone_diophantine_approximation_bounds_3_2 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (computable_with_exp_bound K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem thue_siegel_main_membership (hB : bivariate_decomposition_prop_diophantine_approximation_bounds_3_3) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
    {f : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {τ : index_type_a_diophantine_approximation_bounds_3 R → ℝ} (hn : 1 ≤ n) (rational_in_zmultiples_implies_zero : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 e)
    (h_mem_ideal_3 : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f ∈ ideal_from_degree_bound p c Q)
    (h0 : ∀ I : grid_index_type (const_dep_two n), field_extension_degree p 1 I ≤ c →
      ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
            exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ j f) 1,
        rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
          evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (map_homogeneous_poly p n R F) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K + e))
    (g_nonzero_tau : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
          exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ j f) 2 := by
  have h_k_le_d : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have quadratic_form_real_part_nonnegativity : 0 < n := hn
  have uniform_avg_mem : ∀ l : index_type_a_diophantine_approximation_bounds_3 R, map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) =
      X (⟨(l, 0), quadratic_form_real_part_nonnegativity⟩ : tree_node_tree_pullback_submodule fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^ p ^ (n - 1) := fun l => by
    rw [map_stab, aeval_X, weighted_degree_support.witt_vector_X_coeff (p := p) (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ⟨(l, 0), quadratic_form_real_part_nonnegativity⟩]
    rfl
  have q_exists : ∀ ω : index_type_a_diophantine_approximation_bounds_3 R → ℝ,
      map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        weight_eq_submodule p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact pow_mem_valuation_set_graded_ideal_witt_constructions_4 (mul_mem_valuation_set_graded_ideal_witt_constructions_4 (variable_in_weighted_degree_module ω (l := Sum.inl 0) hn) (variable_in_weighted_degree_module ω (l := Sum.inl 1) hn)) _
  have h_next_component : ∀ g : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g) =
      map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename (embed_fin2 R) g) := fun g => by
    have h : (rename_algebra_hom p n R).comp (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
        (map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename (embed_fin2 R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, uniform_avg_mem,
        map_stab, aeval_X, weighted_degree_support.witt_vector_X_coeff (p := p) (dep := const_dep_two n) ⟨(i, 0), quadratic_form_real_part_nonnegativity⟩, map_pow, rename_algebra_hom]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have h_weight_bound_8 : ∀ {γ : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ →
      rename_algebra_hom p n R P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := fun hP =>
    witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := embed_fin2 R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n}, γ ≤ γ' →
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ →
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ' := fun h hP =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), a.totalDegree ≤ 4 * H →
      rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) ⊔
          null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
              exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ j f) 1) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    intro a ha
    have hfe : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 δ :=
      algebra_map_homogeneous_degree_bound (fun _ => hn) hf
    have h_deformation := filtration_membership_span_decomposition hQ hfe h_mem_ideal_3
    set c₀ := map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f = B at h_deformation ⊢
    induction h_deformation using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have house_pow_le_pow_house : (X 1 : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : rename_algebra_hom p n R (c₀ * (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q * A)) =
          rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) * C := by
        rw [hC, ← map_mul (rename_algebra_hom p n R), hc₀, house_pow_le_pow_house]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have h_homomorphism_result : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine h_weight_bound_8 (mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 (norm_set_mul (bounded_degree_poly_in_module (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K *
        D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mem_ball_mul_of_mem_ball hR h_homomorphism_result
        have h2 : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (map_homogeneous_poly p n R F) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) *
              weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
          submodule_product_monotone_diophantine_approximation_bounds_3_2 (witt_function_monotone_in_k _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact submodule_product_monotone_diophantine_approximation_bounds_3_2 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ h_homomorphism_result)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f δ H rational_in_zmultiples_implies_zero hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            {map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (embed_fin2 R w)) ^ (3 * H)} ⊔
          evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) ⊔
          null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) τ (gamma_sequence γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
              exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ j f) 1) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    intro w a b ha hb hw
    have hE : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a * (X 1 ^ (H - δ) * f))) +
          map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (embed_fin2 R w)) ^ (3 * H) *
            rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) b) := by
      have e1 : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [h_next_component]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X w ^ (3 * H))) =
          map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (embed_fin2 R w)) ^ (3 * H) := by
        rw [h_next_component]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) b, map_mul (rename_algebra_hom p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (submodule_product_monotone_diophantine_approximation_bounds_3_2 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (h_weight_bound_8 (bounded_degree_poly_in_module (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have four_k_eq : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 (q_exists 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨four_k_eq, ?_⟩, ?_⟩)
  · refine mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 (q_exists τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add g_nonzero_tau hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R 1 (Sum.inl 0))) ^
            exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (embed_fin2 R 0)) ^ (3 * H) := by
        show map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R 1 (Sum.inl 1))) ^
            exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (embed_fin2 R 1)) ^ (3 * H) := by
        show map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R 1 (Sum.inr e'))) ^
            exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)) four_k_eq
      rw [one_mul] at h1
      simp only [hU]
      exact submodule_product_monotone_diophantine_approximation_bounds_3_2 (le_sup_left.trans le_sup_left) le_rfl h1

end bounded_height_framework.diophantine_approximation_bounds_2
