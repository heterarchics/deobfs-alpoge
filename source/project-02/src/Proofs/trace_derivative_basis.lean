import Proofs.dual_basis_orthogonality
import Proofs.frame_extension_conditions
import Proofs.pushforward_finsupp
import Proofs.valuation_lattice_reduction_2
import Proofs.valuation_scaling_properties

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

open Module lattice_reduction_core
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem single_basis_derivative_delta (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) {L : Type} [Field L] {S : galois_frame_structure L} {z : ∀ β : S.dependent_pair_type, S.K β.1}
    (hz : ∀ β : S.dependent_pair_type, β.2.to_fin_conversion (z β) = 1) {β : S.dependent_pair_type} {e : ℕ → S.K β.1} (he : has_dual_basis_condition (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.dependent_pair_type) (i : ℕ) : lifted_polynomial_evaluation S 1 z γ (neg_index_shift i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [lifted_polynomial_evaluation] using duality_shifted_index_formula (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [lifted_polynomial_evaluation, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← linear_map_apply_eq_eval_scaled_polynomial _ co (hz _),
      map_zero]

theorem mem_module_from_radical_membership (cl : conjecture_bundle_reduced_basis_valuation) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) {L : Type} [Field L] {S : galois_frame_structure L} {E : ∀ i, divisor_data L (S.K i)}
    (hE : ∀ β ∈ S.count_in_N, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.poly_degree_bound_structure 1 E := by
  obtain ⟨-, curry_pair, ge, -⟩ := convolution_shift_identity_witt_vector_measure.skel L S
  refine Submodule.subset_span ⟨fun i => R_monotone_in_subspace _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, curry_pair]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.count_in_N, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.upper_tail_sup 1 (f γ.1 * S.gen γ) := γ.2.val_mono_valuation_algebraic_properties_3 (by rw [curry_pair, if_pos hγ, hE γ hγ]; omega)
        (γ.2.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((frame_R_characterization cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.val_eq_zero_iff_nonunit cl (γ.2.val_mono_valuation_algebraic_properties_3 zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.action_membership_equiv.2 hβ), mul_zero]

theorem main_derivative_trace_formula (fl : trace_axioms) (interleaved_element_construction : graded_structure_axioms) (cc : graded_commutator_formula) (wi : witt_vector_over_Zp) (cl : conjecture_bundle_reduced_basis_valuation) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation)
    (co : has_valuation_axioms) (la : has_derivative_axioms) (pointwise_eq_of_family_eq : graded_trace_decomposition) (d_tau_bound_inequality : existence_of_solution_object) (sg : solution_transfer_property) {L ι : Type} [Field L] (S : galois_frame_structure L)
    {f : ∀ i, S.K i} {π : ι → S.dependent_pair_type} {D : Finset ι} {z : ∀ β : S.dependent_pair_type, S.K β.1} {N : ℕ} (hD : injective_covering_map S π D)
    (hp : structured_root_derivation_condition S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      is_basis_of L q (S.poly_degree_bound_structure n 0) → ((∀ x ∈ D, structured_dual_basis_condition S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        lifted_polynomial_evaluation S 1 z β (neg_index_shift i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → structured_main_system S n f π D z N e q τ →
      2 * τ = (quadratic_integer_function n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S f z β := by
  have := (S.def_X S.pos.some).char_zero_k
  let α : (∀ i, S.K i) → S.dependent_pair_type → ℤ → L := fun g β i => β.2.basis_enum (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(determinant_wronskian_lattice_reduction_core (α 1) (α (x * f)) + determinant_wronskian_lattice_reduction_core (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := d_tau_bound_inequality L S n z fun β => (hp β).1
  choose T hT cross_term_matrix using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, indexed_twisted_derivation] using split_2.split la (S.X i) n (f i) (g i)
  have coefficient_true_branch := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : trace_decomposition_lattice_reduction_core (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [structured_main_system, trace_decomposition_lattice_reduction_core, hY, hT, degree_limsup_at_epsilon, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, product_gaussian_measure⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := pointwise_eq_of_family_eq L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ product_gaussian_measure (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix x) (cross_term_matrix (x * f)) sp
      (fun β i hi => coefficient_true_branch β i (by convert hi)) ta
    simp only [degree_limsup_at_epsilon]
    push_cast at this ⊢
    linear_combination this / 6
  have perm_cond_apply : ∀ β g (j : ℕ), (∀ γ i, lifted_polynomial_evaluation S 1 z γ (neg_index_shift i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.q_cross_term g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [zeta_function_structure.dual_basis_finsupp_eval, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := commutator_identity fl interleaved_element_construction cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (mem_module_from_radical_membership cl convolution_shift_identity_witt_vector_measure (by simp) fun i =>
      (frame_R_characterization cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show neg_index_shift (-l - 1).toNat = l by rw [neg_index_shift]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (exists_dual_basis_n1 _ cl co (hp β).1).elim fun e he => ⟨_, perm_cond_apply β _ j (single_basis_derivative_delta cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => perm_cond_apply _ _ j (he x hx j), fun v => ?_⟩ (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix x) (cross_term_matrix (x * f)) sp
    (fun β i hi => coefficient_true_branch β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show quadratic_integer_function 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((frame_R_characterization cl).1 ((((convolution_shift_identity_witt_vector_measure.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (convolution_shift_identity_witt_vector_measure.skel L S).2.1, neg_index_shift]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.dependent_pair_type) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem frame_map_zero (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {X : Frame k F} {x : valuation_subring_data_reduced_basis_valuation k F} {z q : F} {m : ℤ} (hz : x.to_fin_conversion z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    dual_coefficient_map X 1 z x (neg_index_shift 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.residue_sum_zero_2 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.frame_vanishing_2 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (frame_R_characterization cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [dual_coefficient_map, zpow_one]

theorem existence_of_basis_and_derivatives (cl : conjecture_bundle_reduced_basis_valuation) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (co : has_valuation_axioms) (rc : valuation_reduction_compatibility) (restrict_to_left_component : push_coefficient_bound_condition) :
    frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.count_in_N →
      (∀ y ∈ S.poly_degree_bound_structure 1 0, ∃ q ∈ X.R 1 0, frame_sup_norm_reduced_basis_valuation X 1 b q ≤ 1 ∧ M.scaled_reduction X 1 q = y) ∧
      ∃ e, has_dual_basis_condition X 1 x (reduced_coordinate M x) e ∧ (∀ j i, M.minimal_bound_implies_main X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        lifted_polynomial_evaluation S 1 (reduction_map_lattice_reduction_core M) β (neg_index_shift i) (M.scaled_reduction X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨derivation_pair_in_closure, -, -, -, -, of_target⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := restrict_to_left_component L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.poly_degree_bound_structure 1 0 ≤ S.poly_degree_bound_structure 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => R_monotone_in_subspace _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, push_single_formula, push_single_eval _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, frame_derivative_formula, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (frame_R_characterization cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (valuation_coefficient_vanishing_iff X co derivation_pair_in_closure 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ neg_index_shift 0 by rw [neg_index_shift]; omega)).elim
          (fun h => (valuation_coefficient_vanishing_iff X co derivation_pair_in_closure 1 _ q).1 ((frame_R_characterization cl).1 hq P) l (by simpa [neg_index_shift] using h))
          fun h => h ▸ frame_map_zero cl co derivation_pair_in_closure hq
      · simpa [Finsupp.single_eq_of_ne c] using (frame_R_characterization cl).1 hq P
    exact ⟨q, hq', (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg le_rfl hq' 1).2 frame_derivative_formula, rfl⟩
  obtain ⟨y, hy⟩ := exists_dual_basis_n1 (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := single_basis_derivative_delta cl co (z := reduction_map_lattice_reduction_core M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.minimal_bound_implies_main X 1 i q ≤ 1 ∧ M.scaled_reduction X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, dual_coefficient_map X 1 (reduced_coordinate M x) x (neg_index_shift i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 eval_one_neg_three_sum_twelve using ih
    obtain ⟨q, hq, frame_derivative_formula, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [push_single_formula]
      refine mem_module_from_radical_membership cl convolution_shift_identity_witt_vector_measure (fun β hβ => by rw [push_single_eval, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have galois_topology_filter := fun i => of_target 1 q (frame_derivative_formula _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (frame_R_characterization cl).1 hq y) (neg_index_shift i)
    simp only [hr, sp, true_and] at galois_topology_filter
    have n1 : witt_congruence_pair b.1 (dual_coefficient_map X 1 (reduced_coordinate M x) x (neg_index_shift (j + 1)) q)⁻¹ (1 : L) := by
      simpa [witt_congruence_pair] using valuation_one_near_one.valuation_one_near_one_implies_inv_near_one b.1 (by simpa [witt_congruence_pair] using galois_topology_filter (j + 1))
    have c0 : dual_coefficient_map X 1 (reduced_coordinate M x) x (neg_index_shift (j + 1)) q ≠ 0 := fun h => by simp [witt_congruence_pair, h] at n1
    refine ⟨(dual_coefficient_map X 1 (reduced_coordinate M x) x (neg_index_shift (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, dual_coefficient_map X 1 (reduced_coordinate M x) x (neg_index_shift (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (R_monotone_in_subspace X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := norm_finset_sum_le_one_and_val_sum hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using norm_smul_le_one_and_val_eq hM (galois_topology_filter (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := norm_sub_le_one_and_val_sub hM (frame_derivative_formula i) a1.1
      simpa [a2.2, a1.2, hr] using norm_smul_le_one_and_val_eq hM n1 a2.1
    · rw [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure 1 (neg_index_shift i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, linear_map_apply_eq_eval_scaled_polynomial, eval_one_neg_three_sum_twelve l (by simpa using hl)], linear_map_apply_eq_eval_scaled_polynomial]
      rcases i with _ | i
      · simp [frame_map_zero cl co derivation_pair_in_closure hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (valuation_coefficient_vanishing_iff X co derivation_pair_in_closure 1 _ q).1 ((frame_R_characterization cl).1 hq x) (neg_index_shift (i + 1)) (by rw [Finsupp.single_eq_same, neg_index_shift]; omega),
          mul_zero]
  choose e e1 e2 eval_one_neg_three_sum_twelve using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (eval_one_neg_three_sum_twelve j)⟩]
  · rintro (_ | j) i
    exacts [by simp [reduction_problem_data.minimal_bound_implies_main], (e2 j i).1]
  · rw [← sp, ← show M.scaled_reduction X 1 (e j) = _ from funext fun i => (e2 j i).2]

def flat_integral_transfer_property : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : valuation_subring_data_reduced_basis_valuation Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q → (∀ x ∈ D, has_dual_basis_condition X n x (reduced_coordinate M x) (e x) ∧ ∀ j i, M.minimal_bound_implies_main X n i (e x j) ≤ 1) →
    main_system_property_lattice_reduction_core X n a D (reduced_coordinate M) N e q τ → ∃ l, witt_congruence_pair b τ l ∧
      structured_main_system S n (lifted_derivation_action_lattice_reduction_core_3 M a) M.sp D (reduction_map_lattice_reduction_core M) N (fun x j => M.scaled_reduction X n (e x j)) (fun j => M.scaled_reduction X n (q j)) l

theorem flat_integral_transfer_holds : conjecture_bundle_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → has_compatible_deriv_val_axioms → rescale_compat_conditions → valuation_reduction_compatibility → derivative_reduction_identity → integral_reduction_transfer → flat_integral_transfer_property := by
  intro cl instance_schmidt_bass_valuation_theory_3 co lo nat_literal_bound rc reindex_multiset_element scaled_reduction L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have shift_deriv := fun i => (reindex_multiset_element L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have adjusted_quadratic_form : ∀ j i, M.minimal_bound_implies_main X n i (q j) ≤ 1 := fun j => (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn (hq j) 1).1 ((orthonormal_basis_norm_bound hon).1 j).le
  have of_target : ∀ x ∈ D, ∀ h, (∀ i, M.minimal_bound_implies_main X n i h ≤ 1) → (∀ y ∉ D, y.upper_tail_sup (-(n * X.K y)) h) → ∀ j,
      witt_congruence_pair b.1 (dual_coefficient_map X n (reduced_coordinate M x) x j (twisted_derivation_apply_lattice_reduction_core X n a h))
        (lifted_polynomial_evaluation S n (reduction_map_lattice_reduction_core M) (M.sp x) j (indexed_twisted_derivation S n (lifted_derivation_action_lattice_reduction_core_3 M a) (M.scaled_reduction X n h))) := fun x hx h frame_derivative_formula hr j => by
    rw [← show M.scaled_reduction X n (twisted_derivation_apply_lattice_reduction_core X n a h) = _ from funext fun i => (shift_deriv i h (frame_derivative_formula i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (shift_deriv _ h (frame_derivative_formula _)).1 (fun y hy e => ?_) j
    have h_approx_growth : y ∉ D := fun h_approx_growth => hy (hI.marks.1 h_approx_growth hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.valuation_uniformizer_val cl.h_val_surjective)).2.1 (hI.norm_bound_term.2 y h_approx_growth) h).2 n (hr y h_approx_growth)
  have evaluation_norm_bound := fun x hx j => of_target x hx (q j) (adjusted_quadratic_form j) fun y _ => by simpa using (frame_R_characterization cl).1 (hq j) y
  have tail := fun j i => norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) D fun x hx => norm_finset_sum_le_one_and_val_sum hM (Finset.range N) fun l _ =>
    norm_smul_le_one_and_val_eq hM (evaluation_norm_bound x hx j (neg_index_shift l)) ((he x hx).2 l i)
  have sigma_fst_is_nat_fn : ∀ j j', ∃ l : L, witt_congruence_pair b.1 (m j j') l := fun j j' => by
    refine ((nat_literal_bound L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_basis_norm_bound hon).2 (m j) j').trans ?_)
    rw [frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (norm_sub_le_one_and_val_sub hM (shift_deriv i _ (adjusted_quadratic_form j i)).1 (tail j i).1).1
  choose m' hm' using sigma_fst_is_nat_fn
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (valuation_finset_sum_lattice_reduction_core _ fun j _ => hm' j j).add (valuation_finset_sum_lattice_reduction_core _ fun x hx => valuation_finset_sum_lattice_reduction_core _ fun j _ =>
      (of_target x hx _ ((he x hx).2 j) (fun y hy => ?_) _).sub_2
        (((scaled_reduction L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (valuation_map_integer _)))
    have kernel_nonzero : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne kernel_nonzero] using (frame_R_characterization cl).1 ((he x hx).1 j).1 y
  · have hd := norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) Finset.univ fun l _ => norm_smul_le_one_and_val_eq hM (hm' j l) (adjusted_quadratic_form l i)
    have := (norm_add_le_one_and_val_add hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (shift_deriv i _ (adjusted_quadratic_form j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem span_implies_linear_independence (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (nat_literal_bound : rescale_compat_conditions) : frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.poly_degree_bound_structure n 0, ∃ q ∈ X.R n 0, frame_sup_norm_reduced_basis_valuation X n b q ≤ 1 ∧ M.scaled_reduction X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q →
      is_basis_of L (fun j => M.scaled_reduction X n (q j)) (S.poly_degree_bound_structure n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have int_to_mv_polynomial_map : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have adjusted_quadratic_form : ∀ j i, M.minimal_bound_implies_main X n i (q j) ≤ 1 := fun j =>
    (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) (int_to_mv_polynomial_map j) 1).1 ((orthonormal_basis_norm_bound hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, witt_congruence_pair b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) Finset.univ fun j _ => norm_smul_le_one_and_val_eq hM (h j) (adjusted_quadratic_form j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (valuation_map_algebra_map (b := b) (l j)).unique_2 ?_
    rw [witt_congruence_pair, map_zero, sub_zero]
    refine ((orthonormal_basis_norm_bound hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (int_to_mv_polynomial_map l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => valuation_map_algebra_map _) i
    exact (hM.extend_valuation_zero i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [push_zero] using ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (int_to_mv_polynomial_map j) (adjusted_quadratic_form j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((nat_literal_bound L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_basis_norm_bound hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
