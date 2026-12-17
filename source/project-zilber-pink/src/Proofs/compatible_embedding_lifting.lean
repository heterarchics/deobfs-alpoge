import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.ring_hom_derivation_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.adic_lifting_conditions
open MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N p M : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {v : transcendental_witness p} {y : vec_2 D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.quaternion_structure v M R} {δ' : W.quaternion_structure v M R'}
  {δ₁ : W.quaternion_structure v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev morphism_compatibility_structure (δ₁ : W.quaternion_structure v M Q) (δ' : W.quaternion_structure v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem bounded_of_succ (c : morphism_compatibility_structure δ₁ δ' η') {x} (t : δ₁.shift_le_x x y) : W.triplet_structure y ((orbit_embedding v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (orbit_embedding v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.main_axioms_valuation_subring_equivalence H N)
def f_i_nonzero (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.f_in_S_j l⟩
def kappa_injective (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.kappa_in_S_j
theorem factorial_le_f : f_i_nonzero A j (W.i j) = 1 := Subtype.ext (div_self (A.zeta_one_nonzero j))
include A
theorem etale_and_subring (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (δ : W.quaternion_structure v M R) : δ.φ.Etale := ((etale_eval2_hom_property _ _ _ (A.etale_and_subring δ.j).1).2.2.2.1 R δ.φ).1.1 δ.to_onnf_abbrev.1
theorem relation_from_support_extension (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.set_indicator_representation y a (ε a)) : W.triplet_structure y ε := fun a => by
  have m := l (A.h_in_S_j j')
  have n := A.h_alpha_nonzero (j' := j') positive_d (A.zeta_one_nonzero j)
  obtain rfl := e.trans (A.S_join_S_j_prime_via_vanishing_invariant l j')
  obtain ⟨k, u⟩ := a.2
  let h : alpha_mul_w_zero S _ m := ⟨_, subring_le_integral_closure_integral_extension_automorphism m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, inverse_in_integral_closure m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.bounded_div_instance (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem exists_commute [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.block_to_move_alt T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, eval2_mv_poly_in_S k w (c j)⟩ * ⟨_, eval2_mv_poly_in_S k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.pS_one_equals_S.ge.trans (A.pS_alpha_le_S positive_d n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem transpose_relation (hp : p.Prime) (δ : W.quaternion_structure v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (kappa_injective A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.to_onnf_abbrev.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (kappa_injective A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).is_lift_unique (A.relation_kappa_a t.lift_zero_mem a))).trans_lt h)
variable [Fact p.Prime] {a b : refined_local_solution_data v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (exists_compl_x : p_adic_completion_uniqueness) (h : compatibility_condition_extension_data_boundedness a δ ι) (f : R →+* B) (c : main_structure_valuation_subgroup_factorization p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((exists_compl_x p _ R _ Fact.out δ.to_onnf_abbrev).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem omega_T_property (h : compatibility_condition_extension_data_boundedness a δ ι) : dual_basis_pair_for_submodule a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.valuation_subring_properties N v)
include P
theorem co (sat : localization_property) (h : compatibility_condition_extension_data_boundedness a δ ι) {f} (c : total_variable_type a i f) (l) : ι (δ.φ (f_i_nonzero A _ l)) = ι (δ.φ (f_i_nonzero A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem index_type_constructor (exists_compl_x : p_adic_completion_uniqueness) (t_is_divisible_by_p : ring_closure_property) (fb : pushout_property) (mk : isomorphism_extension_property_integral_extension_automorphism) (matrix_compatibility_under_map : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (h' : compatibility_condition_extension_data_boundedness b δ' ι') (m : δ₁.equivalence_conditions δ 1 η) (c : morphism_compatibility_structure δ₁ δ' η')
    {γ} (g : γ ∈ D.tag_of 3) {x} (t : δ₁.shift_le_x x y) (t' : δ'.shift_le_x (x.comp η') (multiplicative_action_instance γ y)) {ι₁ : Q →+* Q'} (cp : has_relatively_compact_range p ι₁) (tuple_x : main_structure_valuation_subgroup_factorization p B)
    {ζ : Q' →+* B} {ξ index_map_2} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp index_map_2 ι') :
    ∃ (c : refined_local_solution_data v C s M) (e : Q' ≃+* c.R) (δ₂ : W.quaternion_structure v M Q), compatibility_condition_extension_data_boundedness c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.shift_le_x x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (map_int_to_rat γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = index_map_2 := by
  have le := sup_le δ₁.left_right_mul.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (unit_for g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.pi_fixes_S_j_elements g q).symm.trans e ▸ q), fun a b => ((t_is_divisible_by_p _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.pi_fixes_S_j_elements g a.2).symm.trans e)) t ((hom_group_action_equiv γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := matrix_compatibility_under_map _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := matrix_compatibility_under_map _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up exists_compl_x h _ tuple_x).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, exp_decay_factor, z]) rfl,
    (up exists_compl_x h' _ tuple_x).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, exp_decay_factor, z']) rfl⟩
theorem lifting_existence_in_W (exists_compl_x : p_adic_completion_uniqueness) (t_is_divisible_by_p : ring_closure_property) (fb : pushout_property) (mk : isomorphism_extension_property_integral_extension_automorphism) (matrix_compatibility_under_map : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (h' : compatibility_condition_extension_data_boundedness b δ' ι') (m : δ₁.equivalence_conditions δ 1 η) (c : morphism_compatibility_structure δ₁ δ' η')
    {x} (t : δ₁.shift_le_x x y) (t' : δ'.shift_le_x (x.comp η') y) (tuple_x : main_structure_valuation_subgroup_factorization p B) {ζ : Q →+* B} {ξ index_map_2} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp index_map_2 ι') : ∃ c ∈ W.is_compatible_with_data v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = index_map_2 := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := exists_compl_x p _ Q _ Fact.out δ₁.to_onnf_abbrev
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ tuple_x
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := index_type_constructor A P exists_compl_x t_is_divisible_by_p fb mk matrix_compatibility_under_map h h' m c (one_mem _) t ((gl_rep_one y).symm ▸ t') cp tuple_x z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, norm_one_integral_extension_automorphism ▸ o', q⟩
theorem pushout_existence (fb : pushout_property) (sat : localization_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (h' : compatibility_condition_extension_data_boundedness b δ' ι') {f f'} (c : total_variable_type a i f) (c' : total_variable_type b i' f') (tuple_x : main_structure_valuation_subgroup_factorization p B)
    (fourier_transform_sum_b_identity : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {index_map_2 : b.R →+* B} (e : ∀ l l', ξ (f l) * index_map_2 (f' l') = ξ (f l') * index_map_2 (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.quaternion_structure v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.equivalence_conditions δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = index_map_2.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 fourier_transform_sum_b_identity) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) tuple_x.toIsHausdorff
    fun l l' u w u' w' e1 e2 g_inverse_lipschitz eventually_property_c_at_top => by
      rw [(Subtype.ext e1 : u = f_i_nonzero A _ l), (Subtype.ext e2 : w = f_i_nonzero A _ l'), (Subtype.ext g_inverse_lipschitz : u' = f_i_nonzero A _ l), (Subtype.ext eventually_property_c_at_top : w' = f_i_nonzero A _ l'),
        ξ.comp_apply, ξ.comp_apply, index_map_2.comp_apply, index_map_2.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem W_property_under_hypotheses (shift_deriv : ring_homomorphism_transfer) (exists_compl_x : p_adic_completion_uniqueness) (cover_family_is_cover : valuation_subring_determination_by_jacobian) (pt : embedding_existence_property) (t_is_divisible_by_p : ring_closure_property) (iterated_power_tower_bounded_height_finiteness : specialized_data_property) (fb : pushout_property) (mk : isomorphism_extension_property_integral_extension_automorphism) (matrix_compatibility_under_map : uniqueness_compatibility_property) (sat : localization_property) :
    over_ring_existence (W.is_compatible_with_data v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ index_map_2 tuple_x fourier_transform_sum_b_identity hW pr h_annihilator_2 cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, C_times_plus_T_pow, c, z, z'⟩ := pushout_existence A P fb sat h h' cf cf' tuple_x fourier_transform_sum_b_identity cr
  obtain ⟨Q', _, ι₀, cp⟩ := (exists_compl_x p _ Q _ hp δ₁.to_onnf_abbrev).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.quaternion_structure v (3 * M) R) (a : refined_local_solution_data v C s (3 * M)) ι (h : compatibility_condition_extension_data_boundedness a δ ι) =>
    cover_family_is_cover p v.V _ R _ hp v.lt P.pr.2.2.1 δ.to_onnf_abbrev a.R B ι a.d W₀ j h.cp (omega_T_property h) tuple_x fourier_transform_sum_b_identity fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := iterated_power_tower_bounded_height_finiteness _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((iterated_power_tower_bounded_height_finiteness _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [exp_decay_factor], rfl⟩)
        fun i => derivation_vanishes_under_conditions shift_deriv exists_compl_x hp δ.to_onnf_abbrev h.cp (omega_T_property h) e.toRingHom a'.exists_compl_x c0 _
  obtain ⟨ζ, rfl, -⟩ := up exists_compl_x h₁ ζ tuple_x
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.quaternion_structure v (3 * M) R) (a : refined_local_solution_data v C s (3 * M)) ι, compatibility_condition_extension_data_boundedness a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → adic_compatibility_condition a j ξ → ∃ y, δ.shift_le_x ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up exists_compl_x h (ι₁.comp η) c₁.exists_compl_x
    obtain rfl : ζ.comp θ = ξ := (up exists_compl_x h _ tuple_x).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((exists_compl_x p _ R _ hp δ.to_onnf_abbrev).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, double_submodule_via_product⟩ := q r fun i => derivation_vanishes_on_algebraic_integers _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => derivation_vanishes_under_conditions shift_deriv exists_compl_x hp δ.to_onnf_abbrev h.cp (omega_T_property h) θ c₁.exists_compl_x (fun i => derivation_vanishes_on_algebraic_integers _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact double_submodule_via_product.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.left_right_mul).1 fun b c e => (congrArg Subtype.val ((E _ ((algebraic_element_ring_hom e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).is_lift_unique (e ▸ A.equiv_algebraMap o.lift_zero_mem c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' index_map_2 z' h_annihilator_2
  replace t : δ₁.shift_le_x (x.comp ι₁) y := relation_from_support_extension A δ.left_right_mul.le C_times_plus_T_pow fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (orbit_embedding v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.pi_one_eq_id u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : morphism_compatibility_structure δ₁ δ' η' := ⟨le_sup_right.trans C_times_plus_T_pow.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (bounded_of_succ c t)).1 (t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := index_type_constructor A P exists_compl_x t_is_divisible_by_p fb mk matrix_compatibility_under_map h h' m c g t t' h₁.cp tuple_x z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [exp_decay_factor], rfl⟩,
    fun r c0 => hx _ fun i => derivation_vanishes_under_conditions shift_deriv exists_compl_x hp δ₂.to_onnf_abbrev h₂.cp (omega_T_property h₂) e.symm.toRingHom c₁.exists_compl_x c0 _⟩
omit A P

theorem main_result_step_three (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (cover_family_is_cover : valuation_subring_determination_by_jacobian) (pt : embedding_existence_property) (t_is_divisible_by_p : ring_closure_property) (iterated_power_tower_bounded_height_finiteness : specialized_data_property) (fb : pushout_property) (perturbation_weight : global_solution_property) (mk : isomorphism_extension_property_integral_extension_automorphism)
    (matrix_compatibility_under_map : uniqueness_compatibility_property) (sat : localization_property) : m_def_11 := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ index_map_2 tuple_x fourier_transform_sum_b_identity e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, C_times_plus_T_pow, c, z, z'⟩ := pushout_existence A P fb sat h h' cf cf' tuple_x fourier_transform_sum_b_identity (ξ := ξ) (index_map_2 := index_map_2) fun l l' => by rw [e, e, mul_comm]
  have c : morphism_compatibility_structure δ₁ δ' η' := ⟨le_sup_right.trans C_times_plus_T_pow.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((iterated_power_tower_bounded_height_finiteness _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, two_pow_le_ack_three⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact lifting_existence_in_W A P exists_compl_x t_is_divisible_by_p fb mk matrix_compatibility_under_map h h' m c t (((two_pow_le_ack_three _ _ _ _ δ'.left_right_mul).2 y' y t').2 (((p2 _).2 y' y (t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le)).1 (bounded_of_succ c t))) tuple_x z z',
  W_property_under_hypotheses A P shift_deriv exists_compl_x cover_family_is_cover pt t_is_divisible_by_p iterated_power_tower_bounded_height_finiteness fb mk matrix_compatibility_under_map sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (f_i_nonzero A _ l) = χ (f_i_nonzero A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (factorial_le_f A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have h_alg_independent : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', one_le_y_x, y2, h_zero_set_cover⟩ := index_to_variable χ β h_alg_independent
  have dvd_map : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.zeta_one_nonzero _) _ _).symm (y2 (f_i_nonzero A _ l) (f_i_nonzero A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact laurent_quotient_is_power_series n u))
  have integer_matrix_norm_bound : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show f_i_nonzero A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := exists_commute A χ' one_le_y_x (fun c => div_one (W.κ c) ▸ y2 (kappa_injective A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (integral_preserved_by_ring_hom (χ.comp (kappa_injective A _)) (RingOfIntegers.isIntegral c))))
    (fun l => dvd_map l₀ l n₀ (m₀ l)) (integer_matrix_norm_bound _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, dvd_map l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((generating_mul (integer_matrix_norm_bound _ (ho l m).1) _).trans (div_self (integer_matrix_norm_bound _ n₀))))).map χ'
  obtain ⟨_, eigendecomposition_data, _, δs, -, hδ⟩ := (perturbation_weight _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.left_right_mul.cocycle_ray_open.1 δ.distance_bound_for_approximants_probabilistic_independence_bounds
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := transpose_relation A Fact.out δ u
    have := h_zero_set_cover (inclusion le b) 1 1 (kappa_injective A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (kappa_injective A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β h_alg_independent).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (lift_zeros_mod_nilpotent _ _ _ (etale_and_subring A etale_eval2_hom_property (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, C_times_plus_T_pow, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (zero_implies_property p1).toIsHausdorff fun l l' u w u' w' e1 e2 g_inverse_lipschitz eventually_property_c_at_top => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact h_zero_set_cover _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]; unfold arithmetic_data_bundle_integral_extension_automorphism.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨successor_index_selector, -, submatrix_2⟩, t'⟩ := ((iterated_power_tower_bounded_height_finiteness _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (bounded_of_succ ⟨le_sup_right.trans C_times_plus_T_pow.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (exists_compl_x p _ _ _ Fact.out δ'.to_onnf_abbrev).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up exists_compl_x h' x' (zero_implies_property p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := lifting_existence_in_W A P exists_compl_x t_is_divisible_by_p fb mk matrix_compatibility_under_map h h' m ⟨by rw [successor_index_selector, C_times_plus_T_pow]; exact le_sup_right,
    fun a b n => (congrArg η' (submatrix_2 a)).trans (c _ b n)⟩ t t' (zero_implies_property p1) z (index_map_2 := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.adic_lifting_conditions
