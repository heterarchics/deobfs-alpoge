import Proofs.linear_derivation_polynomial

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

theorem product_of_approximations_transcendence_valuation_bounds {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, lattice_reindexing_linear_maps T (f x) D B) (hn : s.card ≤ n) : lattice_reindexing_linear_maps T (s.map f).prod (n * D) (B ^ n) := by
  refine lattice_reindexing_linear_maps.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (lattice_reindexing_linear_maps.one_2 : lattice_reindexing_linear_maps T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem vanishing_implies_Q_holds (h3 : ideal_generation_bounds) (h4 : bounded_degree_and_evaluation_matrix) : fixed_field_degree_bound := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (kernel_sub T) L := extension_is_normal
  have hi : IsIntegral (kernel_sub T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, perm_cond_apply, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (kernel_sub T) u).map (algebraMap (kernel_sub T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have bounded_degree_representability : P.natDegree = degree_2 T u := by rw [hP, natDegree_map]; rfl
  have domain_conditions : P.roots.card ≤ degree_2 T u := bounded_degree_representability ▸ card_roots' P
  have h_separable_4 : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have nonvanishing_on_closed_ball : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, lattice_reindexing_linear_maps T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := kernel_sub T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.equiv_of_same_kernel g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, lattice_reindexing_linear_maps T (P.derivative.eval x) (degree_2 T u * D) ((2 * B) ^ degree_2 T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact product_of_approximations_transcendence_valuation_bounds h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).sub_2 (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans domain_conditions)
  have h_eval_diff_eq : triple_span_set T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, lattice_reindexing_linear_maps T (s.map P.derivative.eval).prod (degree_2 T u ^ 2 * D) ((2 * B) ^ degree_2 T u ^ 2) := by
    intro s hs
    have := product_of_approximations_transcendence_valuation_bounds (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans domain_conditions)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : eval_ring_hom_transcendence_valuation_bounds_3 T (resultant p p.derivative (degree_2 T u) (degree_2 T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (degree_2 T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, bounded_degree_representability] at this
    rw [← resultant_map_map, ← derivative_map, perm_cond_apply, ← hP, this]
  refine ⟨h_eval_diff_eq ▸ hd u nonvanishing_on_closed_ball, resultant p p.derivative (degree_2 T u) (degree_2 T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact h_separable_4.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aeval_in_over_ring (kernel_sub T) (mem_adjoin_range_T T) _) (hm _ le_rfl)
    rwa [← alg_indep_injective hT.1 (e.trans hΔ.symm)]
  · rw [h_eval_diff_eq]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) nonvanishing_on_closed_ball).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (alg_indep_injective hT.1) (hq.trans perm_cond_apply.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ degree_2 T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
