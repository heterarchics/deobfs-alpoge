import Proofs.ultraproduct_germs_hyperfilter
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial Filter E291425 Matrix ultraproduct_germs_and_hyperfilter
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
noncomputable section
variable {κ : Type} [Field κ]

theorem ultraproduct_germs_and_hyperfilter.card_pos_of_mem {m : ℕ} {ι : Fin 3 → hermitian_complex_structure κ 1} {q : hermitian_complex_structure κ 2} (h : homogeneous_prime_annihilator m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (isUnit_iff_nonvanishing.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem ultraproduct_germs_and_hyperfilter.degree_bound_under {f : homogeneous_injective_system κ 2} {b m ι q} {φ : ℕ → homogeneous_injective_system κ 1} (h : degree_sequence_compatibility f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).factorial_from_nonvanishing 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← eval_bind_one_eq_ev_compose]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (card_pos_of_mem p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem ultraproduct_germs_and_hyperfilter.bounded_degree_sequence_lift {φ : ℕ → homogeneous_injective_system κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : homogeneous_injective_system (germ_of_type κ) 1, ∀ i, structure_good_function (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := ev_const (.of_forall h)
  choose F a using fun i => bounded_seq_has_limit (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (injective_eval_iff_eventually a).2 (.of_forall fun n => (φ n).factorial_from_nonvanishing)⟩, a⟩
def ultraproduct_germs_and_hyperfilter.subfield_map_via_germs (kt : Subfield κ) : Subfield (germ_of_type κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem ultraproduct_germs_and_hyperfilter.eventually_in_subfield_implies_image_in_map {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in eigenvalue_symmetry_condition, s n ∈ kt) : π s ∈ subfield_map_via_germs kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, pi_eq_iff_eventually_eq.2 hr⟩
theorem ultraproduct_germs_and_hyperfilter.property_preserved_under_subfield_map {kt : Subfield κ} (h : algebraically_closed_in_subfield kt) : algebraically_closed_in_subfield (subfield_map_via_germs kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := pi_surjective c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (germ_of_type κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (germ_of_type κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine eventually_in_subfield_implies_image_in_map (((pi_ne_zero_iff_eventually_ne_zero.1 a).and (pi_eq_zero_iff_eventually_zero.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem ultraproduct_germs_and_hyperfilter.eq_scaled_up (ι : Fin 3 → hermitian_complex_structure κ 1) (t : Fin 2 → κ) : scaled_y0 ι t = fun i => eval t (ι i) := by
  funext i
  rw [scaled_y0, aeval_eq_eval]
theorem ultraproduct_germs_and_hyperfilter.main_divisibility_result_approximation_germ_main [IsAlgClosed κ] [CharZero κ] (rational_point_extension : good_triple_properties) {f : homogeneous_injective_system κ 2} {m} {ι : Fin 3 → hermitian_complex_structure κ 1} {q} {Y : Set (zero_counting_open_domain → κ)}
    (p : homogeneous_prime_annihilator m ι q) (parameter_y_at_least_one : ∀ z ∈ Y, z ∘ .inl = scaled_y0 ι (z ∘ .inr)) (y2 : ∀ G : hermitian_complex_structure κ 1, complex_structure_matrix G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : linear_dependence_dichotomy f Y) {l : ℕ} {ψ : homogeneous_injective_system κ 1} {R : Finset (MvPolynomial zero_counting_open_domain κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : forward_invariant_set_structure f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, isometry_structure R (scaled_y0 ι t) (M *ᵥ t)) {P : MvPolynomial zero_counting_open_domain κ} (hP : P ∈ R)
    {G : hermitian_complex_structure κ 2} (g1 : complex_structure_matrix G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial zero_counting_open_domain κ, (∀ i, weighted_homogeneous_approximation_germ_main (A i) (0, 1)) ∧
      ∀ (z : zero_counting_open_domain → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : zero_counting_open_domain)
  have h3 : ∀ z ∈ Y, isometry_structure R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), parameter_y_at_least_one z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((rational_point_extension κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (complex_structure_matrix.is_nonzero_homogeneous_intro hh ne).1
    have w := a z hz s P hP
    rw [parameter_y_at_least_one z hz, eq_scaled_up, aeval_eq_eval] at w
    rw [eval_bind_one_eq_ev_compose, g2] at u
    exact u w
  · obtain ⟨H, hH, d_n_times_sum_squared_plus_one⟩ : ∃ H : hermitian_complex_structure κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← d_n_times_sum_squared_plus_one, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (complex_structure_matrix.is_nonzero_homogeneous_intro hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [d_n_times_sum_squared_plus_one, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem gen_witness_existence : main_conjecture_implies_subvariety_existence_approximation_germ_main := by
  intro rational_point_extension κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (germ_of_type κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have const_nat_is_pred : ∀ {τ : Type} (G : MvPolynomial τ κ), structure_good_function (fun _ => G) (map (algebraMap κ (germ_of_type κ)) G) := structure_good_function.const
  have eval_analytic_at : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (const_nat_is_pred G).eval y
  choose m' m1 rho_inv_mul_eq_one using fun j => ev_const (m := fun n => m (n + j)) (.of_forall fun n => (h.subgroup_closure_from_finite_rank.pr _).1)
  choose ι' q' p1 p2 main_composite_result_height_bounds using fun j => rep_coeff_eq_eval_coeff (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((rho_inv_mul_eq_one j).mono fun n e => e ▸ (h.subgroup_closure_from_finite_rank.pr _).2)
  choose φ' f1 using fun j => bounded_degree_sequence_lift (φ := fun n => φ (n + j)) fun n => degree_bound_under h.subgroup_closure_from_finite_rank _
  have fin : ∀ G : hermitian_complex_structure κ 2, (∀ᶠ n in eigenvalue_symmetry_condition, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (finite_divisors_of_nonzero (fun n => (h.subgroup_closure_from_finite_rank.pr n).2.prime) h.ne ne) d
  have h_embed_pair_commute : ∀ t : ℕ → Fin 2 → κ, scaled_y0 (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => scaled_y0 (ι n) (t n) i :=
    fun t => by simp only [eq_scaled_up]; exact funext fun i => (p2 0 i).eval t
  refine ⟨germ_of_type κ, _, implies_alg_closed, _, subfield_map_via_germs kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, property_preserved_under_subfield_map hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((main_composite_result_height_bounds 0).dvd_eventually (const_nat_is_pred G) d), fun l Z integral_operator_analytic z0 term_one_x total_scale t t' t0 a => ?_,
    fun l ψ R M h_bound_115 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.subgroup_closure_from_finite_rank.step
    exact ⟨π fun n => c (n + j), fun i => ((structure_good_function.G_bind (f1 j) (p2 (j + 1) i)).eq ((structure_good_function.C _).mul (structure_good_function.G_bind (p2 j)
      (const_nat_is_pred (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact eventually_in_subfield_implies_image_in_map (.of_forall fun n => h.valuation_uniform_small_multiple _ i α)
  · choose r hr using fun x : subfield_map_via_germs kt => x.2
    rw [show (Subtype.val : subfield_map_via_germs kt → germ_of_type κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      eval_analytic_at fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((pi_eq_zero_iff_eventually_zero.1 a).and (pi_ne_zero_iff_eventually_ne_zero.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := ultrafilter_lift_surjective t
    obtain ⟨t', rfl⟩ := ultrafilter_lift_surjective t'
    simp only [h_embed_pair_commute, eval_analytic_at, pi_eq_zero_iff_eventually_zero, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (reindex_preserves_property_constructible_predicate_algebraic_geometry.not.1 t0))).mono fun n u =>
      h.one n l Z integral_operator_analytic z0 term_one_x total_scale (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (pi_eq_iff_eventually_eq.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := h_bound_115.weighted_approx_exists P hP
    choose N hN using fun i k => pi_surjective (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, pi_ne_zero_iff_eventually_ne_zero] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : hermitian_complex_structure κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [eval_bind_one_eq_ev_compose]
      congr 2
      funext i
      cases i <;> simp
    have g_at_base : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : hermitian_complex_structure κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (complex_structure_matrix.is_nonzero_homogeneous_intro (bind_preserves_weighted_homogeneity hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) g_at_base).1
    have a' : ∀ᶠ n in eigenvalue_symmetry_condition, ∀ t, ∀ P' ∈ R, eval (Sum.elim (scaled_y0 (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      eventually_forall fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← pi_eq_zero_iff_eventually_zero, ← eval_analytic_at fun n => Sum.elim (scaled_y0 (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', h_embed_pair_commute]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact g_at_base (fin _ ((hM.and a').mono fun n u => main_divisibility_result_approximation_germ_main rational_point_extension (h.subgroup_closure_from_finite_rank.pr n).2 (h.co_decomposition_existence n).1 (h.co_decomposition_existence n).2 (h.fx n) h_bound_115
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end height_chain_conjectures.approximation_germ_main
