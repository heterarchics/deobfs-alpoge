import Proofs.hecke_polynomial_lifting
import Proofs.stable_lattice_existence
import Proofs.lattice_embedding_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A Module Submodule
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {L : structure_alt_jac n} {Z Z' Z'' : nat_le_mul_class n} {W : Submodule ℂ (vec_2 n ℂ)}
theorem span_mono_via_embedding (h : ∀ a ∈ Z, unit_conjugate (int_to_rat_coe a) ∈ W) : cons_bit Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem embedding_membership_iff {a : vec_2 n ℚ} : unit_conjugate (int_to_rat_coe a) ∈ cons_bit Z ↔ a ∈ Z := maps_into_submodule.trans coe_mem_real_span_iff
theorem embedding_preserves_bilinear_form (a b : vec_2 n ℚ) : unit_conjugate (int_to_rat_coe (ad L ℚ a *ᵥ b)) = B L (unit_conjugate (int_to_rat_coe a)) (unit_conjugate (int_to_rat_coe b)) := by rw [← ad_real_mulVec_coe, real_embed_preserves_ad]
theorem span_bilinear_closure (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ cons_bit Z, ∀ b ∈ cons_bit Z', B L a b ∈ cons_bit Z'' := fun _ m =>
  orthogonal_complement_mem_iff.1 (span_mono_via_embedding (W := transpose_2 L (cons_bit Z') (cons_bit Z'')) (fun a u => orthogonal_complement_mem_iff.2 fun _ v => span_mono_via_embedding (W := (cons_bit Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from embedding_preserves_bilinear_form (L := L) a b ▸ embedding_membership_iff.2 (h a u b w)) v) m)
theorem complex_span_finrank_eq_rational : finrank ℂ (cons_bit Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show cons_bit Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : graded_structure n l} {s op m ν h} (r : paired_weight_structure H s op m ν h)
variable (s op h) in
def height_bind_le : s ⊕ s ⊕ s → vec_2 n ℂ := Sum.elim (h ·) (Sum.elim (prime_bound ·) (prime_bound <| op ·))
theorem exp_bound_by_pi (k : ∀ i, height_bind_le s op h i ∈ W) : span ℂ (Set.range (height_bind_le s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem group_hom_ext_on_dense {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem fixed_weight_structure_fixes_embedding (σ : fixed_weight_structure) (a : Fin n) : S σ (prime_bound a) = prime_bound a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem weight_nonzero_implies_vanishing {a o} (e : H.wt a ≠ 0) : property_z_monotone_in_R H o (prime_bound a) = 0 := by
  rw [algebraMap_id, ad_single_basis_image]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.to_onnf_abbrev _ _ _ z).symm))
include r
theorem paired_weight_structure.lift_equiv : LinearIndependent ℂ (height_bind_le s op h) := by
  have c := fun o : s => r.matrix_block_embedding o (r.scaling_factor_existence o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).delta_eq_difference
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.dot_product o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • property_z_monotone_in_R H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.dot_product o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (weight_nonzero_implies_vanishing (r.scaling_factor_existence _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (weight_nonzero_implies_vanishing (c o').weight_at_j_nonzero)
    · exact (r.co _).1 _ (r.scaling_factor_existence _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).weight_at_j_nonzero
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).weight_inverse_exists).trans (c o').weight_inverse_exists.symm)) (r.scaling_factor_existence _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem paired_weight_structure.top_divides_y0 {x} (u : x ∈ kernel_zero_submodule H) : ∀ y ∈ span ℂ (Set.range (height_bind_le s op h)), B H.L x y ∈ span ℂ (Set.range (height_bind_le s op h)) :=
  fun _ v => mem_comap.1 (exp_bound_by_pi (by
    rintro (o | o | o)
    · exact mem_comap.2 (group_hom_ext_on_dense (bilinear_form_vanishes_on_weight_set r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (group_hom_ext_on_dense (bilinear_on_weight_vector u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (group_hom_ext_on_dense (bilinear_on_weight_vector u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem paired_weight_structure.sub_2 : Lie.Sub H.L (span ℂ (Set.range (height_bind_le s op h))) := fun _ u => orthogonal_complement_mem_iff.1 (exp_bound_by_pi (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → prime_bound a ∈ span ℂ (Set.range (height_bind_le s op h)) →
      prime_bound a ∈ transpose_2 H.L (span ℂ (Set.range (height_bind_le s op h))) (span ℂ (Set.range (height_bind_le s op h))) := fun o a e v =>
    orthogonal_complement_mem_iff.2 fun _ w => mem_comap.1 (exp_bound_by_pi (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (height_bind_le s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (height_bind_le s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (b_antisymmetric _ _)).mpr (neg_mem (r.top_divides_y0 (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.unit_shift_lemma o.2 o'.2 f e).2.1 | exact z (r.unit_shift_lemma o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (b_self_zero _)
          | exact (congrArg (· ∈ _) (r.eval_shifted o.2)).mpr g
          | exact (congrArg (· ∈ _) ((b_antisymmetric _ _).trans (congrArg (-·) (r.eval_shifted o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [orthogonal_complement_mem_iff.2 (r.top_divides_y0 (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem paired_weight_structure.rank_in_subset : finrank ℂ (span ℂ (Set.range (height_bind_le s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (height_bind_le s op h)) ⊓ kernel_zero_submodule H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ, (∀ x ∈ kernel_zero_submodule H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (prime_bound a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (height_bind_le s op h)) ⊓ kernel_zero_submodule H = span ℂ (Set.range (height_bind_le s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (exp_bound_by_pi ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.lift_equiv,
    finrank_span_eq_card (r.lift_equiv.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (group_hom_ext_on_dense (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (group_hom_ext_on_dense (p0 _ (r.scaling_factor_existence _ o.2)) (zero_mem _))
  · exact mem_comap.2 (group_hom_ext_on_dense (p0 _ (r.matrix_block_embedding _ (r.scaling_factor_existence _ o.2)).weight_at_j_nonzero) (zero_mem _))
end
theorem property_from_f_structure (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : invariant_subspace_existence := fun D 𝔱 l H P s op m ν h orthogonal_pair_l M r w implies_E galois_span => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have commutator_x : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : fixed_weight_structure) a, (P⁻¹ * P.map σ) a orthogonal_pair_l ≠ 0 → S σ (P *ᵥ prime_bound orthogonal_pair_l) = (P⁻¹ * P.map σ) a orthogonal_pair_l • P *ᵥ prime_bound a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).vec_single_of_vanishing e ((M.sj σ).nonzero_weight_reflects_from_H0 e w), ← mulVec_mulVec, pi, s_matrix_compat, fixed_weight_structure_fixes_embedding]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (height_bind_le s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.sub_2 x a y b, (commutator_x x y).symm⟩
  have top_divides_y0 : ∀ x ∈ cons_bit 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.top_divides_y0 ((M.eval_shift_hom _).1 ((pi x).symm ▸ a)) y b, (commutator_x _ y).symm⟩
  have v0 : P *ᵥ prime_bound orthogonal_pair_l ≠ 0 := fun z => implies_E (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ prime_bound orthogonal_pair_l) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a orthogonal_pair_l ≠ 0 := by
      by_contra! z
      refine s_nonzero_preservation (σ := σ) v0 ?_
      rw [s_matrix_compat, fixed_weight_structure_fixes_embedding, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col orthogonal_pair_l = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (galois_span a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ prime_bound orthogonal_pair_l) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ prime_bound c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (galois_span c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.zero_ring_subsingleton o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (commutator_x _ _).trans (by rw [r.eval_shifted o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := gcd_in_span_bound a2 fun σ => min (V.comap (S σ)) (comap_lie_sub_of_symmetry sub σ) fun ρ => mem (ρ.trans σ)
  have y0_in_domain_X : unit_conjugate D.y₀ ∈ cons_bit 𝔱 := maps_into_submodule.2 M.tower_one_lower_bound.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ prime_bound orthogonal_pair_l ∈ cons_bit Z → T ≤ Z := fun Z a b x c =>
    embedding_membership_iff.1 (min _ (span_bilinear_closure a) (fun σ => linear_map_preserves_set σ _ b) (hT ▸ embedding_membership_iff.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ prime_bound orthogonal_pair_l ∈ cons_bit Z → (∀ x ∈ Z, unit_conjugate (ad D.L ℝ D.y₀ *ᵥ int_to_rat_coe x) ∈ W) → P *ᵥ prime_bound orthogonal_pair_l ∈ W := fun Z W a b => by
    have c : B D.L (unit_conjugate D.y₀) (P *ᵥ prime_bound orthogonal_pair_l) ∈ W := span_mono_via_embedding (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from real_embed_preserves_ad (L := D.L) _ _ ▸ b x i) a
    rw [← pi (unit_conjugate D.y₀), commutator_x, bilinear_on_weight_vector ((M.eval_shift_hom _).1 ((pi _).symm ▸ y0_in_domain_X)), mulVec_smul] at c implies_E
    exact (W.smul_mem_iff (left_ne_zero_of_smul implies_E)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ int_to_rat_coe x ∈ real_span_lie T := fun x a => maps_into_submodule.1 (by rw [real_embed_preserves_ad, hT]; exact top_divides_y0 _ y0_in_domain_X _ (hT ▸ embedding_membership_iff.2 a))
  refine ⟨T, ⟨⟨⟨M.tower_one_lower_bound.1.1, fun x a y b => embedding_membership_iff.1 (by rw [embedding_preserves_bilinear_form, hT]; exact sub _ (hT ▸ embedding_membership_iff.2 a) _ (hT ▸ embedding_membership_iff.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => maps_into_submodule.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => embedding_membership_iff.1 (by rw [embedding_preserves_bilinear_form, hT]; exact top_divides_y0 _ (embedding_membership_iff.2 a) _ (hT ▸ embedding_membership_iff.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← complex_span_finrank_eq_rational, ← complex_span_finrank_eq_rational, complex_span_inf, hT, show cons_bit 𝔱 = (kernel_zero_submodule H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.eval_shift_hom _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.eval_shift_hom y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.rank_in_subset]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, matrix_degree_bounded.good_submodule_condition D.y₀ 𝔱 Z ∧ ∃ y ∈ real_span_lie Z, (P⁻¹ *ᵥ unit_conjugate y) orthogonal_pair_l ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj orthogonal_pair_l ∘ₗ P⁻¹.mulVecLin)) (lie_algebra_galois_descent.2 fun _ => trivial) fun x _ =>
        M.tower_one_lower_bound.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj orthogonal_pair_l ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ prime_bound orthogonal_pair_l) orthogonal_pair_l = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (submodule_contains_weight_vector M.σ (W := (cons_bit Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ cons_bit Z from commutator_x g v ▸ span_bilinear_closure z.2.1 _ ((M.eval_shift_hom g).2 i) _ j) (show P *ᵥ _ ∈ cons_bit Z from (pi _).symm ▸ maps_into_submodule.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
