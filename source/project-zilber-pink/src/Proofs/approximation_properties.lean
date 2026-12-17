import Proofs.algebraic_transfer_localization
import Proofs.ackermann_valuation_transfer
import Proofs.alg_indep_transfer
import Proofs.delta_composition_transfer
import Proofs.graded_algebra_evaluation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.C.submodule_join_and_sequence
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C)
open M (variable_radius_two galois_analytic_division_framework closure_under_transitivity)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem boundedness_monotone_in_radius (h : triangular_group_structure ℂ R a u) (l : R ≤ R') : triangular_group_structure ℂ R' a u := fun j => (h j).imp fun _ p => ⟨mv_poly_height_bound_mono p.1 l, p.2⟩
theorem zero_is_approximable_valuation_approximation_transfer (l : 1 ≤ R) : triangular_group_structure ℂ R a (0 : ℂ) := bounded_polynomial_root_bound (φ := Prod.snd) (fun _ => K.P.approx_poly_identity (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem sparse_quadratic_pointwise_iff {f : σ → β} (h : ∀ i, triangular_group_structure ℂ R a (f i)) : triangular_group_structure ℂ R a f := fun j => h j.1 j.2
theorem approximable_pair {γ : Type} [derivation_basis_structure ℂ γ] {v : γ} (h : triangular_group_structure ℂ R a u) (h' : triangular_group_structure ℂ R a v) : triangular_group_structure ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem relation_component_wise [sc_reaches_class s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 k) z (z i) :=
  bounded_polynomial_root_bound (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (filter_add_step s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : closure_under_transitivity s.F)
include r1
theorem definable_x (φ : β → ℂ → ℂ) [h : transcendental_witness ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : triangular_group_structure ℂ (s.tower_10_pow_100 k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a c :=
  have b : to_lex_ordering ℂ α + to_lex_ordering ℂ β ≤ s.tower_10_pow_100 k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.bounded_succ_instance k ▸ r1 α β _ (s.f_preserves_bound k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (bounded_polynomial_root_bound (h.up l).h e n)
variable [sc_reaches_class s (Fintype.card σ) 0] (h : triangular_group_structure ℂ (s.tower_10_pow_100 k) z c) (h' : triangular_group_structure ℂ (s.tower_10_pow_100 k) z c')
theorem approximable_sum_of_products [sc_reaches_class s n 0] {f g : Fin n → ℂ} (h : ∀ i, triangular_group_structure ℂ (s.tower_10_pow_100 k) z (f i)) (h' : ∀ i, triangular_group_structure ℂ (s.tower_10_pow_100 k) z (g i)) (l : 9 ≤ k := by omega) :
    triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) z (∑ i, f i * g i) :=
  definable_x r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (approximable_pair (sparse_quadratic_pointwise_iff h) (sparse_quadratic_pointwise_iff h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem approximable_matrix_inverse_entry [sc_reaches_class s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : sq_matrix n ℂ} (h : ∀ i j, triangular_group_structure ℂ (s.tower_10_pow_100 k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 2)) z (Y i j) :=
  s.bounded_succ_instance (k + 1) ▸ r1 _ (sq_matrix n ℂ) _ (s.f_preserves_bound _) (count_in_set s _ _) (count_in_set s _ _) z J _ (boundedness_monotone_in_radius (fun p => h p.1 p.2.1 p.2.2) s.up) (boundedness_monotone_in_radius (fun _ => ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance
    ((σ → ℂ) × sq_matrix n ℂ) (sq_matrix n ℂ) _ (s.f_preserves_bound k) (count_in_set s _ _) (count_in_set s _ _) (fun _ p => p.1.2 * p.2 = 1) (bounded_equivalence_monotone s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.bounded_succ_instance k).symm))
theorem analytic_at_succ_power [sc_reaches_class s n 0] (n0 : 0 < n) (h : triangular_group_structure ℂ (s.tower_10_pow_100 k) z (c ^ n)) (l : 9 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) z c :=
  definable_x r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem analytic_at_succ_mul (l : 9 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) z (c * c') :=
  definable_x r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (approximable_pair h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem analytic_at_succ_div (l : 9 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact zero_is_approximable_valuation_approximation_transfer (K.P.iterate_R_ge_two (s.f_preserves_bound _))
  exact definable_x r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (approximable_pair h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem row_reduce_factorization {D : data_bundle_almost_complex_lattice_automorphic} {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n : ℕ} (c c' : evaluation_subspace.derivation_basis_structure μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : sq_matrix n B} (left_kernel_of_one_minus_eps : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (q_bracket_bound : ∀ b i, Q 0 (J b i))
    (pm_identity : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => q_bracket_bound _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, left_kernel_of_one_minus_eps]; exact row_expansion_formula b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → vec_2 D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(pm_identity _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((pm_identity _ _ (a _)).2 j).1, ((pm_identity _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, delta_basis_expansion c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem property_monotone_in_R_weight_approximation_proportionality_4 {f} (h : M.bounded_moment_condition m R f) (l : R ≤ R') : M.bounded_moment_condition m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨mv_poly_height_bound_mono p.1 l, p.2⟩, k.2.2.2⟩
theorem exists_ring_hom_extending_ev (h : height_growth_structure ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : triangular_group_structure ℂ R (variable_radius_two m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, analytic_path_structure R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, two_pow_le_ack_three⟩ := K.R.opt P
  have eval_fst_map : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (variable_radius_two m ξ, t) (map (algebraMap algebraic_closure_Q_in_C ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (variable_radius_two m ξ) : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (two_pow_le_ack_three ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at eval_fst_map
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((eval_fst_map _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap algebraic_closure_Q_in_C ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.height_of_map_injective (algebraMap algebraic_closure_Q_in_C ℂ) (coeff_map (algebraMap algebraic_closure_Q_in_C ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← eval_fst_map, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end fast_growing_bounds_algebraic.C.submodule_join_and_sequence
