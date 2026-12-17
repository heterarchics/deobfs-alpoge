import Proofs.galois_subgroup_conditions
import Proofs.ad_map_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem big_O_add (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem big_O_mul (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem nat_cast_le_X_pow (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem big_O_pow (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem bound_under_scaling {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem card_matrix_zmod (n N : ℕ) : Nat.card (sq_matrix n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem exists_max_on_nonempty_set {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem zmod_matrix_equiv_iff {n N : ℕ} (o : 0 < N) {A B : sq_matrix n ℤ} :
    congruent_mod_n N A B ↔ ∀ (l : ℕ) [Fact l.Prime], abs_val_le_pow ‖(N : ℚ_[l])‖ (theta_linear_map (l := l) (map_int_to_rat A) - theta_linear_map (map_int_to_rat B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], theta_linear_map (l := l) (map_int_to_rat A) - theta_linear_map (map_int_to_rat B) = (map_int_to_rat (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [theta_linear_map, map_int_to_rat]
  have := bilinear_intertwine_iff_adjoint (A := map_int_to_rat (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [map_int_to_rat, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem fixing_subgroup_membership {k : vector_field_and_frame_conditions} {σ : fixed_weight_structure} : σ ∈ bounded_chart_structure k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem decomposition_group_antitone {k k' : vector_field_and_frame_conditions} (h : k ≤ k') : bounded_chart_structure k' ≤ bounded_chart_structure k := fixingSubgroup_antitone _ _ h
theorem product_sum_eval (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : vector_field_and_frame_conditions} {A B : Subgroup (bounded_chart_structure k)} {r r' : ℕ}
def growth_bound_structure (A : Subgroup (bounded_chart_structure k)) : Prop := ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ ∀ σ : bounded_chart_structure k, σ.1 ∈ bounded_chart_structure k' → σ ∈ A
def compatible_lift_data (r : ℕ) (A : Subgroup (bounded_chart_structure k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : bounded_chart_structure k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ.1 → σ ∈ A
theorem growth_bound_structure.good_map_inter (a : growth_bound_structure A) (b : growth_bound_structure B) : growth_bound_structure (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (decomposition_group_antitone le_sup_left h), b σ (decomposition_group_antitone le_sup_right h)⟩⟩
theorem growth_bound_structure.mono (a : growth_bound_structure A) (h : A ≤ B) : growth_bound_structure B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem compatible_lift_data.mono (a : compatible_lift_data r A) (h : A ≤ B) (d : r ∣ r') : compatible_lift_data r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem congruence_subgroup_div_mono {N : Subgroup fixed_weight_structure} (a : ramification_controlled_set r N) (d : r ∣ r') : ramification_controlled_set r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem exists_positive_level_congruence (galois_discriminant_cond : galois_discriminant_condition) (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ ramification_controlled_set r (bounded_chart_structure k) :=
  have := product_sum_eval k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (galois_discriminant_cond k).2⟩
theorem growth_bound_structure.property_R_monotone_with_params (galois_discriminant_cond : galois_discriminant_condition) (a : growth_bound_structure A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := product_sum_eval k'
  have : (bounded_chart_structure k').FiniteIndex := ⟨(galois_discriminant_cond k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (bounded_chart_structure k').subgroupOf (bounded_chart_structure k)) a).index_ne_zero
theorem valuation_subring_from_prime_ideal_valuation_galois_descent (is_evaluation_lift_propagation : bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) : ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (A : Subgroup (bounded_chart_structure k)) (τ : bounded_chart_structure k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → growth_bound_structure A → ramification_controlled_set r (bounded_chart_structure k) → compatible_lift_data r A → ∃ (p : ℕ) (v : rule_entry p), ∃ g ∈ A, diophantine_valuation_approximation.has_relatively_compact_range v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := is_evaluation_lift_propagation.imp fun c h k _ A τ r n height_zero_real ⟨k', _, o⟩ u u' => by
  have := product_sum_eval k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (bounded_chart_structure k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, decomposition_group_antitone le_sup_left m⟩, o _ (decomposition_group_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) height_zero_real
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (galois_discriminant_cond k).1] using f⟩
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} (R : galois_representation_structure_valuation_integrality_spectral C k y) {M N : ℕ} {σ τ s : bounded_chart_structure k}
theorem preserves_mem (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) : unitary_condition D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem congruence_mul_compat_congruence_subgroup_bounds (h : R.differential_matrix_data N σ τ) (a b : bounded_chart_structure k) : R.differential_matrix_data N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (lifting_condition_integrality_embedding_bounded.mul (v := p_adic_val l) (preserves_mem R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (preserves_mem R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem congruence_symm_congruence_subgroup_bounds (h : R.differential_matrix_data N σ τ) : R.differential_matrix_data N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ valuation_rank_negation (v := p_adic_val l) (h l)
theorem congruence_trans (h : R.differential_matrix_data N σ τ) (h' : R.differential_matrix_data N τ s) : R.differential_matrix_data N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ lifting_condition_integrality_embedding_bounded.add (v := p_adic_val l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (bounded_chart_structure k) where
  carrier := {σ | R.differential_matrix_data N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := congruence_trans (by simpa using congruence_mul_compat_congruence_subgroup_bounds p 1 b) q
  inv_mem' {a} p := congruence_symm_congruence_subgroup_bounds (by simpa using congruence_mul_compat_congruence_subgroup_bounds p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.differential_matrix_data _ _ 1 by simpa using congruence_mul_compat_congruence_subgroup_bounds p g g⁻¹⟩
theorem congruence_iff_in_kernel : R.differential_matrix_data N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.differential_matrix_data _ _ 1 by simpa using congruence_mul_compat_congruence_subgroup_bounds h τ⁻¹ 1, fun h => by simpa using congruence_mul_compat_congruence_subgroup_bounds h τ 1⟩
theorem lower_monotone_in_level (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (padic_norm_monotone_under_divisibility h)
theorem K_R_prime_power_approximation {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : abs_val_le_pow (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem Z_satisfies_relation {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : sq_matrix n ℚ_[l]} (p : abs_val_le_pow r (X - A)) (q : abs_val_le_pow r (Y - B)) : abs_val_le_pow r (X - Y) ↔ abs_val_le_pow r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (lifting_condition_integrality_embedding_bounded.add (v := p_adic_val l) (valuation_rank_negation p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (lifting_condition_integrality_embedding_bounded.add (v := p_adic_val l) p h).add (valuation_rank_negation q)⟩
theorem K_R_membership_criterion (o : 0 < N) {u} (h : C.is_Galois_equivariant_pair σ.1 y y u) : σ ∈ K R N ↔ congruent_mod_n N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact Z_satisfies_relation ((R.lim σ u h l).2 N o) fun i j => by simp [theta_linear_map, map_int_to_rat, one_apply]).trans (zmod_matrix_equiv_iff o).symm
variable (R)
theorem K_R_index_bound (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact card_matrix_zmod D.n N ▸ bound_under_scaling _ (fun σ => (u σ N).map Int.cast) fun a b e => congruence_iff_in_kernel.1 fun l _ =>
    (Z_satisfies_relation ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((zmod_matrix_equiv_iff o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem K_R_satisfies_property (o : 0 < N) : growth_bound_structure (K R N) := (R.cocycle_ray_open N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (K_R_membership_criterion o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem corner_pair {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem idempotent_convex_combination_product_special {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using corner_pair (b := b) (d := 1) e p (Commute.one_right ε)
theorem aeval_map_ring_homomorphism {F' : Type} [Field F'] (i : F →+* F') (A : sq_matrix n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem adjoin_map_mem_subalgebra {F' : Type} [Field F'] (i : F →+* F') {A x : sq_matrix n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (aeval_map_ring_homomorphism i A P).symm⟩
theorem rational_matrix_embedding_compatibility {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : sq_matrix n ℚ) : (theta_linear_map A).map i = map_ofReal_formula A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : sq_matrix n ℂ}
theorem matrix_spectrum_cardinality_bound (g : sq_matrix n ℂ) : matrix_spectrum_cardinality g ≤ n := by
  classical
  rw [matrix_spectrum_cardinality, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem power_invariance_congruence_subgroup_bounds (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : spectral_torsion_free g) {m : ℕ} (o : 0 < m) :
    matrix_spectrum_cardinality (ε * g ^ m + (1 - ε)) = matrix_spectrum_cardinality (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, idempotent_convex_combination_product_special e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := corner_pair (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (sq_matrix n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, matrix_spectrum_cardinality, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem conjugation_invariance_congruence_subgroup_bounds {W A B : sq_matrix n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : matrix_spectrum_cardinality (ε * B + (1 - ε)) = matrix_spectrum_cardinality (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [matrix_spectrum_cardinality, matrix_spectrum_cardinality, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem maximization_exists (h : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (ε : sq_matrix n ℂ) : ∃ d, ∀ g : sq_matrix n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : sq_matrix n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → matrix_spectrum_cardinality (ε * g + (1 - ε)) ≤ matrix_spectrum_cardinality (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : sq_matrix n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (matrix_spectrum_cardinality (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (matrix_spectrum_cardinality_bound _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {R : galois_representation_structure_valuation_integrality_spectral C k y} {σ : bounded_chart_structure k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : sq_matrix D.n ℂ}
theorem rho_l_sigma_in_adjoin (log : p_adic_log_spectrum_bound) (h : σ ∈ K R (l ^ 2)) {a} (p : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).2 a p).2.2 fun a b => (K_R_prime_power_approximation h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (sup_valuation_norm_pos (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem commute_epsilon_rho_map (log : p_adic_log_spectrum_bound) (h : σ ∈ K R (l ^ 2)) (e : unit_coefficient_in_valuation_ring D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (adjoin_map_mem_subalgebra i (rho_l_sigma_in_adjoin log h p)) (by rw [map_ad_map]; exact e.2.1 _)
theorem rho_power_invariance (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (h : σ ∈ K R (l ^ 2)) (e : unit_coefficient_in_valuation_ring D ε) {m : ℕ} (o : 0 < m) :
    approx_norm i ε (R.ϱ l (σ ^ m)) = approx_norm i ε (R.ϱ l σ) := by
  rw [approx_norm, map_pow, Matrix.map_pow]
  exact power_invariance_congruence_subgroup_bounds e.1 (commute_epsilon_rho_map i log h e) ((preserves_mem R l σ).1.1.map i.mapMatrix) ((twisted_coeval_term _).1 l i _ (K_R_prime_power_approximation h)) o
theorem commute_w_map {W : sq_matrix D.n ℚ_[l]} (h : linear_constraints D W) : ∀ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, Commute (map_ofReal_formula ω) (W.map i) := fun ω a => by
  rw [← rational_matrix_embedding_compatibility i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem commute_epsilon_w_map (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) {W : sq_matrix D.n ℚ_[l]} (h : linear_constraints D W) (e : unit_coefficient_in_valuation_ring D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (centralizer_idempotent_decomp D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact commute_w_map i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem rho_power_evaluation_formula (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) {W : sq_matrix D.n ℚ_[l]} {δ : sq_matrix D.n ℚ} {c e : ℕ} (u : unitary_condition D.L W) (h : linear_constraints D W) (p : W * theta_linear_map δ ^ e = R.ϱ l σ ^ c * W)
    (q : unit_coefficient_in_valuation_ring D ε) (j : ℕ) : approx_norm i ε (R.ϱ l (σ ^ (c * j))) = matrix_spectrum_cardinality (ε * map_ofReal_formula δ ^ (e * j) + (1 - ε)) :=
  conjugation_invariance_congruence_subgroup_bounds (u.1.1.map i.mapMatrix) (commute_epsilon_w_map i centralizer_idempotent_decomp h q) (by
    rw [← rational_matrix_embedding_compatibility i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem approximate_function (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.galois_descent_data_approximation_admissibility} {k y} (R : galois_representation_structure_valuation_integrality_spectral C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (bounded_chart_structure k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, unit_coefficient_in_valuation_ring D ε → ∀ τ ∈ K R (l ^ 2), approx_norm i ε (R.ϱ l τ) ≤ approx_norm i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (centralizer_idempotent_decomp D).2
  choose d Q q_bracket_bound pm_identity ev_negation_identity using maximization_exists (n := D.n) ne
  refine (dvd_map (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm fintype_index => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), approx_norm i ε (R.ϱ l τ) ≤ approx_norm i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_set (S := K R (l ^ 2)) (fun τ => approx_norm i ε (R.ϱ l τ)) (fun _ => matrix_spectrum_cardinality_bound _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fintype_index τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (rho_power_invariance i twisted_coeval_term log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨fintype_index⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, ackermann_bound_by_A, e0, iterate_ack_four_le_ack_six, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => K_R_prime_power_approximation (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(q_bracket_bound _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), pm_identity _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, iterate_ack_four_le_ack_six _ b.1 fun u v => (K_R_prime_power_approximation b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ ackermann_bound_by_A
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (ev_negation_identity ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
