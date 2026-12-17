import Proofs.adic_embedding_rigidity
import Proofs.galois_descent_valuation_6
import Proofs.galois_descent_automorphism
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization
import Proofs.admissible_ring_torsion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A
open Matrix Finset Filter Topology almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit almost_complex_lattice_automorphic.L
open E (vector_field_and_frame_conditions)
open frobenius_lift_framework (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → sq_matrix n ℤ} {g g' X : sq_matrix n ℚ_[l]}
abbrev zeta_eval_triple (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev smul_linear_map (R : Type) [Field R] [CharZero R] (a : vec_2 n ℚ) : vec_2 n R := fun i => a i
theorem nat_le_pow_T {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem height_zero_real : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem span_of_algebra_map_image (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem poly_size_bound {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => nat_le_pow_T (h k)) height_zero_real)
def subsequence_convergence (u : ℕ → sq_matrix n ℤ) (g : sq_matrix n ℚ_[l]) : Prop := Tendsto (fun k => zeta_eval_triple l (u (l ^ k))) atTop (𝓝 g)
theorem subsequence_convergence.congr_pred (t : subsequence_convergence u g) (h : ∀ N, 0 < N → congruent_mod_n N (u N) (u' N)) : subsequence_convergence u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  poly_size_bound (fun k => h _ (span_of_algebra_map_image k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem subsequence_convergence.mul (t : subsequence_convergence u g) (t' : subsequence_convergence u' g') : subsequence_convergence (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem subsequence_convergence.map_submodule_by_linear (t : subsequence_convergence u g) {a : vec_2 n ℤ} {b : ℕ → vec_2 n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => smul_linear_map ℚ_[l] (cast_vec_int_to_rat (b k))) atTop (𝓝 (g *ᵥ smul_linear_map _ (cast_vec_int_to_rat a))) := tendsto_pi_nhds.2 fun i =>
  (poly_size_bound (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, cast_vec_int_to_rat, smul_linear_map])).congr fun _ => (Rat.cast_intCast _).symm
theorem subsequence_convergence.int (t : subsequence_convergence u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem strong_implies_subsequence_convergence (h : structure_good_function u g) : subsequence_convergence u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) height_zero_real)
theorem subsequence_convergence.box_eqv (t : subsequence_convergence u g) {ψ : ℕ → sq_matrix n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (frobenius_lift_framework.map_int_to_rat (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := nat_le_pow_T (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [frobenius_lift_framework.map_int_to_rat, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) height_zero_real).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N'))
include c
theorem galois_equivariant_pair_implies_approx_sequence {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using nat_le_pow_T (c _ _ (span_of_algebra_map_image k') (pow_dvd_pow l a) i j)
theorem subsequence_convergence.ultralimit (t : subsequence_convergence u g) : structure_good_function u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => galois_equivariant_pair_implies_approx_sequence c a i j⟩)
theorem subsequence_convergence_exists : ∃ g : sq_matrix n ℚ_[l], subsequence_convergence u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (galois_equivariant_pair_implies_approx_sequence c a i j)) height_zero_real)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem matrix_norm_mul_le {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have height_zero_real := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg height_zero_real ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) height_zero_real))
theorem conjugation_preserves_dense_generation {a a' : sq_matrix n ℚ_[l]} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    auxiliary_structure_hypotheses_transcendence_flatness_framework (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (matrix_norm_mul_le (matrix_norm_mul_le i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def cyclic_vector_property_cartan_subalgebra_spectral {F : Type} [NormedField F] (l : ℕ) (g X : sq_matrix n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem cyclic_vector_property_cartan_subalgebra_spectral.map {F : Type} [NormedField F] (h : cyclic_vector_property_cartan_subalgebra_spectral l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : cyclic_vector_property_cartan_subalgebra_spectral l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem cyclic_vector_property_cartan_subalgebra_spectral.int {g' X' : sq_matrix m ℚ_[l]} (h : cyclic_vector_property_cartan_subalgebra_spectral l g X) (h' : cyclic_vector_property_cartan_subalgebra_spectral l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (vec_2 n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : vec_2 n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem cyclic_vector_property_cartan_subalgebra_spectral.map_complement (h : cyclic_vector_property_cartan_subalgebra_spectral l g X) {a : vec_2 n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show cyclic_vector_property_cartan_subalgebra_spectral l (1 : sq_matrix n ℚ_[l]) 0 by simp [cyclic_vector_property_cartan_subalgebra_spectral]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def closure_transfer_across_spans (l : ℕ) [Fact l.Prime] (U : nat_le_mul_class n) : Submodule ℚ_[l] (vec_2 n ℚ_[l]) := .span _ (smul_linear_map _ '' U)
theorem span_le_of_mem {U : nat_le_mul_class n} {W : Submodule ℚ_[l] (vec_2 n ℚ_[l])} (h : ∀ a, cast_vec_int_to_rat a ∈ U → smul_linear_map _ (cast_vec_int_to_rat a) ∈ W) : closure_transfer_across_spans l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show smul_linear_map ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • smul_linear_map _ a from funext fun i => by simp [smul_linear_map],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem subsequence_convergence.eval_shift_hom (t : subsequence_convergence u g) {U : nat_le_mul_class n} (h : perm_agreeing_below u U U) : ∀ a ∈ closure_transfer_across_spans l U, g *ᵥ a ∈ closure_transfer_across_spans l U :=
  span_le_of_mem (W := (closure_transfer_across_spans l U).comap g.mulVecLin) fun a m => by
    choose b bound_iterated k_leq_R_bound using fun k => h _ (span_of_algebra_map_image (l := l) k) a m
    exact (closure_transfer_across_spans l U).closed_of_finiteDimensional.mem_of_tendsto (t.map_submodule_by_linear k_leq_R_bound) (.of_forall fun k => Submodule.subset_span ⟨_, bound_iterated k, rfl⟩)
theorem ring_hom_maps_span_to_complex (j : ℚ_[l] →+* ℂ) {U : nat_le_mul_class n} {a : vec_2 n ℚ_[l]} (h : a ∈ closure_transfer_across_spans l U) : j ∘ a ∈ cons_bit U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : vec_2 n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem good_filter {R S : Type} [CommRing R] [CommRing S] {L : structure_alt_jac n} (φ : R →+* S) (x : vec_2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem matrix_vecMul_map_commutes {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : vec_2 n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem alg_hom_rename (j : ℚ_[l] →+* ℂ) (a : vec_2 n ℚ) : j ∘ smul_linear_map _ a = smul_linear_map ℂ a := funext fun _ => map_ratCast j _

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) {σ σ' : fixed_weight_structure} {g g' X : sq_matrix D.n ℚ_[l]} {x x' : vec_2 D.n ℚ_[l]} {k k' : vector_field_and_frame_conditions}
def has_real_valuation_class (σ : fixed_weight_structure) (g : sq_matrix D.n ℚ_[l]) : Prop := ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ subsequence_convergence u g
def TransferData (σ : fixed_weight_structure) (g : sq_matrix D.n ℚ_[l]) (x : vec_2 D.n ℚ_[l]) : Prop := has_real_valuation_class C y σ g ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework g (ad D.L _ x)
variable {C y}
theorem span_le_iff_galois_condition {P : transcendental_witness l} {W : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ} : h_nonzero C k y P ≤ W ↔ ∀ σ g x, stabilizer_of_coloring k σ → TransferData C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.ultralimit (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, strong_implies_subsequence_convergence t⟩, e⟩⟩
theorem has_real_valuation_class.mul : has_real_valuation_class C y σ g → has_real_valuation_class C y σ' g' → has_real_valuation_class C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem has_real_valuation_class.pow (h : has_real_valuation_class C y σ g) (m : ℕ) : has_real_valuation_class C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem has_real_valuation_class.action_preserves_membership : has_real_valuation_class C y σ g → ∃ g', has_real_valuation_class C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := subsequence_convergence_exists (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).congr_pred (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem has_real_valuation_class.ad_mul_vec_swap_right : has_real_valuation_class C y σ g → parabolic_automorphism_structure D.L g := fun ⟨u, m, t⟩ x => by
  refine span_le_of_mem (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L _)
    (LinearMap.mulRight _ g ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (span_rational_characterization.2 fun _ => trivial)
  have e : ∀ a, zeta_eval_triple l (ad D.L ℤ a) = ad D.L _ (smul_linear_map ℚ_[l] (cast_vec_int_to_rat a)) := fun a =>
    (good_filter _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).congr_pred fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (subsequence_convergence.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.map_submodule_by_linear fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem has_real_valuation_class.span_implies (t1 : ring_homomorphism_properties) : has_real_valuation_class C y σ g → ∀ a ∈ D.exists_commute (D.minimal_sub_object y), g *ᵥ smul_linear_map _ a = smul_linear_map _ a := fun ⟨u, m, t⟩ a h =>
  span_le_of_mem (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.map_submodule_by_linear (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (mem_span_iff_ad_zero.1 (coe_mem_real_span h) y (projection_satisfies_relation (C.wf _ _ _ _ m).1).2.2) _ i (span_of_algebra_map_image k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (theta_log_map : p_adic_log_spectrum_bound) (P : transcendental_witness l)
include theta_log_map P
theorem digit_weighted_with_piecewise_gamma {g X : sq_matrix n ℚ_[l]} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g X) : cyclic_vector_property_cartan_subalgebra_spectral l g X := ((theta_log_map l _ P.j).2.1 g X h).2.2
theorem deep (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (fin : exists_torsion_bound) (h : C.monotone_predicate_le k y) : ∃ E : vector_field_and_frame_conditions, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, stabilizer_of_coloring E σ →
    ∃ (g : sq_matrix D.n ℚ_[l]) (x : _), TransferData C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (span_of_algebra_map_image (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (opaque_implication_3 D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := subsequence_convergence_exists (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (theta_log_map l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.ultralimit (C.wf _ _ _ _ m).2.2.2.1 2 i j) (nat_le_pow_T (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := digit_weighted_with_piecewise_gamma theta_log_map P e
  obtain ⟨x, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie (bounded_lattice_approximation.mem_limit_set_implies_in_domain h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (span_of_algebra_map_image (l := l) s).ne'
    have := (has_real_valuation_class.pow ⟨u, m, t⟩ r).ad_mul_vec_swap_right a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ad_subtractive_simultaneous_diagonalization_lie, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem independence_of_extension (a : k ≤ k') [FiniteDimensional ℚ k'] : h_nonzero C k' y P = h_nonzero C k y P := by
  obtain ⟨_ | N, triangular_action_conditions, hN⟩ := exists_power_fixing k'
  · exact triangular_action_conditions.false.elim
  refine (span_le_iff_galois_condition.2 fun σ g x f => span_le_iff_galois_condition.1 le_rfl σ g x fun b m => f b (a m)).antisymm (span_le_iff_galois_condition.2 fun σ g x _ h => ?_)
  have := span_le_iff_galois_condition.1 (le_refl (h_nonzero C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [ad_smul_linear_bilinear_symplectic_bounds, Nat.cast_smul_eq_nsmul]; exact ((theta_log_map l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')] at this
theorem lies_in_lie_subalgebra : Lie.Sub D.L (h_nonzero C k y P) := fun a ha b hb => by
  rw [Lie.commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
  refine (span_le_iff_galois_condition (W := (h_nonzero C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff, ← good_filter]
  obtain ⟨g', h', e⟩ := h.1.action_preserves_membership
  have st : ∀ b ∈ h_nonzero C k y P, g.map P.j *ᵥ b ∈ h_nonzero C k y P :=
    (span_le_iff_galois_condition (W := (h_nonzero C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (matrix_vecMul_map_commutes P.j g z ▸ span_le_iff_galois_condition.1 le_rfl _ _ _
      ((of_lb_and k).mul_mem ((of_lb_and k).mul_mem f f') ((of_lb_and k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.ad_mul_vec_swap_right.ad_linear_expansion e z ▸
        conjugation_preserves_dense_generation w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((theta_log_map l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ h_nonzero C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A
