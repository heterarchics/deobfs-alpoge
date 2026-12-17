import Proofs.intertwining_eigenspace
import Proofs.adjoint_action_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
open W (isomorphism_intertwining commutant_of_lie_element over_morphism_component_properties irreducibility_and_nonzero theta_functoriality)
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {e e' f ω : sq_matrix D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def matrix_mv_polynomial_entries (e : sq_matrix D.n ℝ) : Prop := is_idempotent_adjoint_compatible D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, is_idempotent_adjoint_compatible D ω → ∃ c : ℝ, ω * e = c • e
lemma max_bound_bounded_arithmetic_instances_3_2 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma D_closed_under_mul (a : is_idempotent_adjoint_compatible D e) (b : is_idempotent_adjoint_compatible D f) : is_idempotent_adjoint_compatible D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma omega_transpose_commutes (a : is_idempotent_adjoint_compatible D ω) : ωᵀ * neg_j_times_tau D.L D.y₀ = neg_j_times_tau D.L D.y₀ * ω := by
  have : Commute (left_mult_conjugation D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [neg_j_times_tau, mul_neg, neg_mul, ← mul_assoc, a.transpose_relation, mul_assoc, mul_assoc, this.eq]
lemma D_in_span_of_generators (a : is_idempotent_adjoint_compatible D ω) : ω ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • over_morphism_component_properties (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (int_to_rat_coe z)) i) j)
  simp only [ad_real_commutes_with_coe, mul_apply, map_to_real_x, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma matrix_mv_polynomial_entries.weight_equiv_negation (a : matrix_mv_polynomial_entries D e) (b : matrix_mv_polynomial_entries D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : sq_matrix D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.special_perm_commutes_with_product b.1 ▸ z)).symm.trans ((b.1.special_perm_commutes_with_product a.1).trans (k a.2.1 h z)))
lemma matrix_mv_polynomial_entries.finsupp_of_tuple {r : ℕ} {f : Fin r → sq_matrix D.n ℝ} (a : ∀ i, matrix_mv_polynomial_entries D (f i)) (b : matrix_mv_polynomial_entries D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).weight_equiv_negation b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma c_vertex_element : ∀ k (f : sq_matrix D.n ℝ), f.rank = k → is_idempotent_adjoint_compatible D f → f * f = f → f ∈ AddSubmonoid.closure {e | matrix_mv_polynomial_entries D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, is_idempotent_adjoint_compatible D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie D.mem) (omega_transpose_commutes w)
  have m : ∀ t, is_idempotent_adjoint_compatible D (c.E t) := fun t x => (c.iterated_power_tower_bounded_height_finiteness c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => max_bound_bounded_arithmetic_instances_3_2 fun v => by rw [← mulVec_mulVec, c.spectral_idempotent_fixes_eigenvector (c.spectral_idempotent_eigenvector t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from max_bound_bounded_arithmetic_instances_3_2 fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.spectral_decomposition_identity]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (max_bound_bounded_arithmetic_instances_3_2 fun v => ?_))) _ rfl
    (D_closed_under_mul (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.special_perm_commutes_with_product (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).special_perm_commutes_with_product a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.spectral_idempotent_eigenvector]
lemma decomposition_of_identity (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (r : ℕ) (e : Fin r → sq_matrix D.n ℝ), (∀ i, matrix_mv_polynomial_entries D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (c_vertex_element (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, matrix_mv_polynomial_entries D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).weight_equiv_negation (a j) fun h => n ?_⟩
  have := matrix_mv_polynomial_entries.finsupp_of_tuple a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : data_bundle_almost_complex_lattice_automorphic) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : sq_matrix D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  embed_to_r_vector : π * s = e
  term_soudpy : e * π = π
  property_embedding_monotone_in_R : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : matrix_mv_polynomial_entries D₀ (s * π)
lemma exists_tau_matching_JQ {N X : ℕ} (b : theta_functoriality D₀ D ι N X) (a : matrix_mv_polynomial_entries D e) (v : vec_2 D.n ℝ) : ∃ u, (e * map_to_real_x ι) *ᵥ u = e *ᵥ v :=
  (real_span_le_iff (W := (LinearMap.range (e * map_to_real_x ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : is_idempotent_adjoint_compatible D (map_to_real_x ω) := is_idempotent_adjoint_compatible.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • int_to_rat_coe x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← coe_matrix_vecMul_commute, ← coe_matrix_vecMul_commute, mulVec_mulVec _ e, a.1.special_perm_commutes_with_product w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact coe_add_2 x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show int_to_rat_coe (c • x) = (c : ℝ) • int_to_rat_coe x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) mem_real_span_top
lemma Sc_exists_under_conditions {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : matrix_mv_polynomial_entries D e) (trace_zero_sl2_subalgebra : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (term_soudpy : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (one_le_y_x : κ *ᵥ D₀.y₀ ∈ special_mu_set D.L) (coefficient_true_branch : π * left_mult_conjugation D₀.L D₀.y₀ = left_mult_conjugation D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (M_nonsingular (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, transpose_relation D₀.L ℝ * A = transpose_relation D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((transpose_relation D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, transpose_relation D₀.L ℝ * s = πᵀ * transpose_relation D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← ad_transpose_anti_commute, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, ad_transpose_anti_commute, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.transpose_relation, ← Matrix.mul_assoc, ← transpose_mul, term_soudpy])
  have ce : ∀ ω : sq_matrix D₀.n ℝ, is_idempotent_adjoint_compatible D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := trace_zero_sl2_subalgebra v
      have matrix_right_inverse : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have matrix_left_inverse : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← term_soudpy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, matrix_right_inverse]
      have unit_shift_lemma : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, matrix_right_inverse]
      rw [← Matrix.mul_assoc, matrix_left_inverse, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, unit_shift_lemma, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (max_bound_bounded_arithmetic_instances_3_2 fun v => by
    have q : neg_j_times_tau D₀.L D₀.y₀ * s = πᵀ * neg_j_times_tau D.L (κ *ᵥ D₀.y₀) := by
      rw [neg_j_times_tau, neg_j_times_tau, ← commutes_simultaneous_diagonalization_lie D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← commutes_simultaneous_diagonalization_lie one_le_y_x,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, coefficient_true_branch]
    have k : ∀ u w, u ⬝ᵥ neg_j_times_tau D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ neg_j_times_tau D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have integer_matrix_one : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((posDef_simultaneous_diagonalization_lie D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := trace_zero_sl2_subalgebra v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((posDef_simultaneous_diagonalization_lie one_le_y_x).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [integer_matrix_one, mulVec_zero, dotProduct_zero])))
  have embed_to_r_vector : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : is_idempotent_adjoint_compatible D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, embed_to_r_vector, term_soudpy]
  refine ⟨c⁻¹ • s, embed_to_r_vector, term_soudpy, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← embed_to_r_vector, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← embed_to_r_vector, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.special_perm_commutes_with_product c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, term_soudpy, Matrix.mul_smul]
lemma finite_selection_bound {N X : ℕ} (b : theta_functoriality D₀ D ι N X) (a : matrix_mv_polynomial_entries D e) : ∃ s, Sc D₀ D (e * map_to_real_x ι) e s := by
  have h := hom_equivariance_of_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have term_soudpy : e * (e * map_to_real_x ι) = e * map_to_real_x ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * map_to_real_x ι * ad D₀.L ℝ u = ad D.L ℝ (map_to_real_x ι *ᵥ u) * (e * map_to_real_x ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * map_to_real_x ι) *ᵥ u) = e * ad D.L ℝ (map_to_real_x ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have one_le_y_x := X_mem_domain_of_L (b.2.2.2.1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  have coefficient_true_branch : e * map_to_real_x ι * left_mult_conjugation D₀.L D₀.y₀ = left_mult_conjugation D.L (map_to_real_x ι *ᵥ D₀.y₀) * (e * map_to_real_x ι) := by
    simp only [left_mult_conjugation, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact Sc_exists_under_conditions a (exists_tau_matching_JQ b a) term_soudpy p1 p2 one_le_y_x coefficient_true_branch
lemma main_application_U {N X : ℕ} (s₀ : irreducibility_and_nonzero D₀) (s₁ : irreducibility_and_nonzero D) (b : theta_functoriality D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → sq_matrix D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, matrix_mv_polynomial_entries D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * map_to_real_x ι) (e i) (s i)) ∧ ∀ f, matrix_mv_polynomial_entries D₀ f → Nat.card {i // s i * (e i * map_to_real_x ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := decomposition_of_identity D
  choose s hs using fun i => finite_selection_bound b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : transpose_relation D₀.L ℝ * ∑ i, s i * (e i * map_to_real_x ι) = (map_to_real_x ι)ᵀ * transpose_relation D.L ℝ * map_to_real_x ι := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, sum_mulVec,
      ad_finset_sum, ← one_mul (ad D.L ℝ (map_to_real_x ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← hom_equivariance_of_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have real_inner_product_compatibility : ∀ D : data_bundle_almost_complex_lattice_automorphic, map_to_real_x (transpose_relation D.L ℚ) = transpose_relation D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : sq_matrix D₀.n ℚ, map_to_real_x w = ∑ i, s i * (e i * map_to_real_x ι) := ⟨(transpose_relation D₀.L ℚ)⁻¹ * (ιᵀ * transpose_relation D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← real_inner_product_compatibility, ← rat_det_mul, mul_nonsing_inv_cancel_left _ _ (M_nonsingular D₀.mem).isUnit, rat_det_mul, rat_det_mul, real_inner_product_compatibility]; rfl)⟩
  have c := matrix_mv_polynomial_entries.finsupp_of_tuple (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * map_to_real_x ι) = f} = m at c
  have w_of_EE_identity : map_to_real_x (w - (m : ℚ) • 1) = ∑ i, s i * (e i * map_to_real_x ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [map_to_real_x, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have w_of_WEx_identity : is_idempotent_adjoint_compatible D₀ (map_to_real_x (w - (m : ℚ) • 1)) := fun x => by
    simp only [w_of_EE_identity, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : vec_2 D₀.n ℚ}, int_to_rat_coe x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← coe_matrix_vecMul_commute, ← ad_real_mulVec_coe, mulVec_mulVec, ← w_of_WEx_identity, ← mulVec_mulVec, coe_matrix_vecMul_commute, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) w_of_EE_identity).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at w_of_EE_identity
  have t := congrArg trace (sub_eq_zero.1 (w_of_EE_identity.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).embed_to_r_vector), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem isomorphism_existence_via_trivial_instance : isomorphism_existence := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := main_application_U s₀ s₁ b
  obtain ⟨r', e', s', p', h_finrank_sum_eq, o', h', c'⟩ := main_application_U s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * map_to_real_x ι)) (g := fun i => s' i * (e' i * map_to_real_x ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : matrix_mv_polynomial_entries D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * map_to_real_x ι') = s i * (e i * map_to_real_x ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * map_to_real_x ι)) (g := fun i => s' i * (e' i * map_to_real_x ι')) _
  obtain ⟨g, hg⟩ : ∃ g : sq_matrix n ℝ, g = ∑ i, e' (τ i) * map_to_real_x ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * map_to_real_x ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).property_embedding_monotone_in_R, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).property_embedding_monotone_in_R]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * map_to_real_x ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).term_soudpy]
  have eta2_over_eta3_cubed : ∀ i, g * (e i * map_to_real_x ι) = e' (τ i) * map_to_real_x ι' := fun i => by
    rw [← (h i).term_soudpy, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).embed_to_r_vector, (h' _).term_soudpy]
  have analytic_zeta_polynomial_dependence_result : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).property_embedding_monotone_in_R, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).embed_to_r_vector, (h i).property_embedding_monotone_in_R]
  have gi : g * map_to_real_x ι = map_to_real_x ι' := by
    rw [← Matrix.one_mul (map_to_real_x ι), ← Matrix.one_mul (map_to_real_x ι'), ← h_finrank_sum_eq, ← τ.sum_comp, τ.sum_comp, h_finrank_sum_eq.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans h_finrank_sum_eq.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => eta2_over_eta3_cubed i
  have i : Is L L' g (∑ i, e i * map_to_real_x ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← h_finrank_sum_eq, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, eta2_over_eta3_cubed, (h' _).embed_to_r_vector], fun x => by
    rw [show x = ∑ i, (e i * map_to_real_x ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).embed_to_r_vector, ← sum_mulVec, e1, one_mulVec], mulVec_sum, ad_finset_sum,
      ad_finset_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, eta2_over_eta3_cubed, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), analytic_zeta_polynomial_dependence_result, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eta2_over_eta3_cubed]⟩
  have one_le_y_x := b.2.2.2.1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.affine_set (a := map_to_real_x ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) (X_mem_domain_of_L one_le_y_x) ((on_X_is_X one_le_y_x).ge matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)⟩, gi, fun ω w => ?_⟩
  have w' : is_idempotent_adjoint_compatible ⟨n, L, a, m⟩ (over_morphism_component_properties ω) := is_idempotent_adjoint_compatible.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * map_to_real_x ι * s' (τ i) = g' at i
  refine ⟨g * over_morphism_component_properties ω * g', D_in_span_of_generators fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have matrix_right_inverse := i.h (g' *ᵥ x)
  have matrix_left_inverse : ad L ℝ (g' *ᵥ x) * over_morphism_component_properties ω = over_morphism_component_properties ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.b_matrix_equality_from_gamma] at matrix_right_inverse
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← matrix_right_inverse, mul_assoc g, matrix_left_inverse, mul_assoc (g * over_morphism_component_properties ω), i.symm.h]
  simp only [mul_assoc]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
