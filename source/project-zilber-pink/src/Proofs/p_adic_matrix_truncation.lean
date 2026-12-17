import Proofs.valuation_lifting_axioms
import Proofs.galois_stable_family_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.M
open Matrix almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.Z.OpSubgroupStructure PadicInt
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {σ τ : fixed_weight_structure} {x x' y y' : vec_2 D.n ℝ} {u w : ℕ → sq_matrix D.n ℤ} {M : ℕ}
  {γ : gl_int D.n}

def gamma_existence_2 (j : ℕ) : sq_matrix n ℤ_[p] →+* sq_matrix n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def matrix_int_to_zmod (N : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod N) := (Int.castRingHom _).mapMatrix
def over_implies : sq_matrix n ℤ →+* sq_matrix n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma proj_int_eq_lift (A : sq_matrix n ℤ) : gamma_existence_2 j (over_implies (p := p) A) = matrix_int_to_zmod _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma truncation_iff_entrywise_divisibility {a b : sq_matrix n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ gamma_existence_2 j a = gamma_existence_2 j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma truncation_injective {a b : sq_matrix n ℤ_[p]} (h : ∀ j, gamma_existence_2 j a = gamma_existence_2 j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma truncation_monotone_p_adic_approximation_lemmas {i : ℕ} {a b : sq_matrix n ℤ_[p]} (l : i ≤ j) (h : gamma_existence_2 j a = gamma_existence_2 j b) : gamma_existence_2 i a = gamma_existence_2 i b :=
  truncation_iff_entrywise_divisibility.1 fun k k' => (pow_dvd_pow _ l).trans (truncation_iff_entrywise_divisibility.2 h k k')
lemma truncation_iff_norm_bound {a b : sq_matrix n ℤ_[p]} : gamma_existence_2 j a = gamma_existence_2 j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← truncation_iff_entrywise_divisibility, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma truncation_separates_points {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : sq_matrix n ℤ_[p], gamma_existence_2 j a = gamma_existence_2 j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (truncation_iff_norm_bound.1 h k k').trans_lt l
lemma linear_map_lift : 0 < p ^ j := pow_pos hp.out.pos j
lemma three_p_pow_j_pos : 0 < 3 * p ^ j := Nat.mul_pos three_pos linear_map_lift
variable {a b : sq_matrix D.n ℤ_[p]}
lemma mk_iff : structure_special_element_closure_congruence C σ y y' a ↔ ∃ w, C.is_Galois_equivariant_pair σ y y' w ∧ ∀ j, gamma_existence_2 j a = matrix_int_to_zmod _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (truncation_iff_entrywise_divisibility (b := over_implies (w (p ^ j)))).trans (by rw [proj_int_eq_lift])
omit hp in
lemma galois_equivariant_pair_implies_approx_sequence (m : C.is_Galois_equivariant_pair σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : congruent_mod_n N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma is_lift_unique (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair σ y y' w) {N : ℕ} (triangular_action_conditions : 0 < N) : congruent_mod_n N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (transfer_from_class C).map_submodule_by_linear m (one_mem _) ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r L.field_property_instance dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N triangular_action_conditions
lemma compatible_family_gives_truncation (m : C.is_Galois_equivariant_pair σ y y' w) : ∃ a : sq_matrix D.n ℤ_[p], ∀ j, gamma_existence_2 j a = matrix_int_to_zmod _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast relation_M_symmetric (galois_equivariant_pair_implies_approx_sequence m linear_map_lift (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma lift_matches_truncation (h : structure_special_element_closure_congruence C σ y y' a) (m : C.is_Galois_equivariant_pair σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : sq_matrix D.n ℤ} (c : congruent_mod_n M (u M) A) :
    gamma_existence_2 j a = matrix_int_to_zmod _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (congruent_mod_N_iff_map_zmod.1 (relation_M_transitive (is_lift_unique m m' linear_map_lift) (relation_M_transitive (galois_equivariant_pair_implies_approx_sequence m M0 d) (approx_cong_of_dvd d c))))
lemma quotient_unique (h : structure_special_element_closure_congruence C σ y y' a) (h' : structure_special_element_closure_congruence C σ y y' b) : a = b := h.elim fun _ m => truncation_injective fun _ =>
  (lift_matches_truncation h m.1 linear_map_lift dvd_rfl congruent_mod_N_refl).trans (lift_matches_truncation h' m.1 linear_map_lift dvd_rfl congruent_mod_N_refl).symm
lemma quotient_composition (h : structure_special_element_closure_congruence C σ x y a) (h' : structure_special_element_closure_congruence C τ y y' b) : structure_special_element_closure_congruence C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.tag_of 3) : structure_special_element_closure_congruence C 1 y (multiplicative_action_instance γ y) (over_implies (p := p) γ.1) :=
  mk_iff.2 ⟨_, (transfer_from_class C).one' m g, fun _ => proj_int_eq_lift _⟩
lemma inverse_twist_relation (h : structure_special_element_closure_congruence C σ y y' a) : ∃ b, structure_special_element_closure_congruence C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := compatible_family_gives_truncation (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, truncation_injective fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (matrix_int_to_zmod (p ^ j))]; exact congruent_mod_N_iff_map_zmod.1 (c _ linear_map_lift)⟩
lemma twist_elements_in_domain (h : structure_special_element_closure_congruence C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma twist_commute_gamma (g : γ ∈ D.tag_of 3) (h : structure_special_element_closure_congruence C σ y y a) (h' : structure_special_element_closure_congruence C σ (multiplicative_action_instance γ y) (multiplicative_action_instance γ y) b) : b * over_implies γ.1 = over_implies γ.1 * a :=
  quotient_unique (σ := σ) (quotient_composition (mk_one (twist_elements_in_domain h).1 g) h' :) (quotient_composition h (mk_one (twist_elements_in_domain h).1 g) :)
lemma twist_gamma_conjugation (g : γ ∈ D.tag_of 3) (h : structure_special_element_closure_congruence C σ y y a) : structure_special_element_closure_congruence C σ (multiplicative_action_instance γ y) (multiplicative_action_instance γ y) (over_implies γ.1 * (a * over_implies γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (scaled_sum_in_lattice g (twist_elements_in_domain h).1) (inv_mem g)
  rw [action_inv_right] at this
  exact (quotient_composition (quotient_composition this h) (mk_one (twist_elements_in_domain h).1 g) :)
omit hp in
lemma map_ad_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : vec_2 D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma ring_hom_map_matVec_mul {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : sq_matrix n R) (x : vec_2 n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma twist_scalar_is_lie_element (h : structure_special_element_closure_congruence C σ y y' a) : Lie.is_good_transform D.L a := by
  obtain ⟨b, -, e⟩ := inverse_twist_relation h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => truncation_injective fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : matrix_int_to_zmod _ _ = matrix_int_to_zmod _ _ := congruent_mod_N_iff_map_zmod.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (linear_map_lift (p := p) (j := j)) z).1
  rw [map_mul, map_mul, matrix_int_to_zmod, map_ad_map, map_ad_map, ring_hom_map_matVec_mul, ← matrix_int_to_zmod, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, gamma_existence_2, map_ad_map, map_ad_map, ring_hom_map_matVec_mul]
  exact c
omit hp in
lemma theta_fixed_points_exist (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (proportional_entries_from (C.θ M) c₀ x i) = proportional_entries_from (C.θ M) c₀ x i) : ∃ w, C.is_Galois_equivariant_pair σ x x w ∧ congruent_mod_n M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 block_matrix_type z).1 x m
  have q := (C.ex M σ M0 block_matrix_type z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 block_matrix_type).1.sep _ q.2.1 _ m).1 (rel_from_commuting_products ((theta_nonzero_equiv_under_relation q _).2 n) n fun i => (h i).symm.trans (sigma_preserves q _ i))
  have r := ((zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ k).2.2.1 β (set_antitone_in_M block_matrix_type g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : sq_matrix D.n ℤ) ▸ approx_cong_mul (unit_in_set_implies_coprime g) c⟩
lemma subfield_fixed_twist_existence {F : Subfield ℂ} (r : rational_point_def C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : sq_matrix D.n ℤ_[p], structure_special_element_closure_congruence C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := theta_fixed_points_exist three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (compatible_family_gives_truncation m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (tag_of : Z.subring_containment_property) : existence_axiom := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (compatible_family_gives_truncation m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => quotient_unique h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => twist_scalar_is_lie_element, fun F y r => ?_⟩
  choose! ρ h using fun σ f => subfield_fixed_twist_existence (p := p) (σ := σ) r f
  refine ⟨ρ, h, quotient_unique (h 1 fun _ _ => rfl) (by simpa [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => quotient_unique (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (quotient_composition (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := truncation_separates_points (p := p) (n := D.n) e
  have block_matrix_type := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ three_p_pow_j_pos block_matrix_type).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (proportional_entries_from (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ three_p_pow_j_pos block_matrix_type).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((tag_of D C _ 0 Fin.elim0 c₀ ⟨three_p_pow_j_pos, ⟨1, block_matrix_type, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := theta_fixed_points_exist three_p_pow_j_pos block_matrix_type (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [lift_matches_truncation (h σ f) m three_p_pow_j_pos (dvd_mul_left _ _) c, map_one, map_one]

end almost_complex_lattice_automorphic.p_adic_galois_framework.M
