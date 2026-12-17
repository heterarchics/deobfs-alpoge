import Proofs.weight_root_decomposition
import Proofs.e6_e7_root_system
import Proofs.e6_e7_normalizer_rank

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.X
open Matrix LieAlgebra LieModule almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT Finset
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H 𝔲 : LieSubalgebra ℂ 𝔤} {r : ℕ}
  {b : Basis (Fin r) H} [IsKilling ℂ 𝔲] {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {μ y : 𝔲}

theorem cartan_matrix_vector_decomposition {M : Matrix (Fin r) (Fin r) ℤ} (h : 4 ≤ r) (k : Is M (CartanMatrix.D r)) : ∃ y p, M *ᵥ y = (2 : ℤ) • p ∧ y ⬝ᵥ p = 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨e, k⟩ := k
  obtain rfl : M = (CartanMatrix.D (r + 4)).submatrix e e := (reindex e e).eq_symm_apply.2 k
  refine ⟨(Pi.single (Fin.natAdd r 2) 1 - Pi.single (Fin.natAdd r 3) 1) ∘ e, (Pi.single (Fin.natAdd r 2) 1 -
    Pi.single (Fin.natAdd r 3) 1) ∘ e, (submatrix_mulVec_equiv _ _ e e).trans (funext fun i => ?_),
    (comp_equiv_dotProduct_comp_equiv _ _ e).trans (by simp)⟩
  simp only [Function.comp_assoc, e.self_comp_symm, Function.comp_id, Function.comp_apply, mulVec_sub, mulVec_single_one,
    Pi.sub_apply, col_apply, lifted_derivation _ _ h, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd, smul_eq_mul,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  grind
theorem proportional_entries_from (R : approximable_by_witness H 𝔲) (m : y.1 ∈ H) (c : ∀ z : 𝔲, ⁅y, ⁅y, ⁅y, z⁆⁆⁆ = ⁅y, z⁆) : ∃ (δ : ℤ) (p : Fin r → ℤ), δ ≠ 0 ∧ has_base_supp b (δ • ⟨y, m⟩) p := by
  classical
  obtain ⟨I, _, B, w, W⟩ := exists_weight_data b
  have := b.isLieAbelian_cartan
  have ad_orthogonality : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  let T := H.comap 𝔲.incl
  have : IsLieAbelian T := ⟨fun x y => Subtype.ext (Subtype.ext (ad_orthogonality _ x.2 _ y.2))⟩
  have : T.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun (y : 𝔲) k => R.2.1 y y.2 fun t l => (lie_skew _ _).symm.trans
    (neg_eq_zero.2 (B.forall_coord_eq_zero_iff.1 fun j => by
      have := congrArg (B.repr · j) (ad_orthogonality t l.2 ⁅t, y.1⁆ ((T.mem_normalizer_iff' y).1 k ⟨t, l.1⟩ l.2))
      simpa [bracket_repr_eigenvector (W.span_covers_top ⟨t, l.2⟩)] using this))) T.le_normalizer⟩
  obtain ⟨ι, _, ⟨b'⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι T) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem T).nonempty_base.some).nonempty⟩
  obtain ⟨J, _, B', w', W'⟩ := exists_weight_data b'
  choose q _ e using fun i => uniform_ball (x := y) ((pow_three _).trans (LinearMap.ext c)) (b'.sl2 i).e_ne_zero
    (b'.baseSupp_apply_smul_e i ⟨y, m⟩).symm
  choose η k using fun i j => (M.le_one_of_le_enum (sl2_triple_preserved_under_injective_map (f := 𝔲.incl) Subtype.val_injective (b'.sl2 i)) (b.sl2 j).e_ne_zero
    (b.baseSupp_apply_smul_e j ⟨_, (b'.h' i).2⟩).symm).1
  have := congrArg (fun t : T => t.1.1) (sub_eq_zero.1 (W'.is_lift_unique (x := b'.A.det • ⟨y, m⟩ - ∑ j, (adjugate b'.A *ᵥ q) j • b'.h' j)
    fun i => by rw [map_sub, h_prime_has_base_supp, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_zsmul, e]; simp))
  refine ⟨_, (adjugate b'.A *ᵥ q) ᵥ* of η, b'.nondegen.det_ne_zero, fun j => ?_⟩
  rw [show b'.A.det • (⟨y, m⟩ : H) = ∑ i, (adjugate b'.A *ᵥ q) i • ⟨_, (b'.h' i).2⟩ from Subtype.ext (by simpa using this)]
  simp only [map_sum, map_zsmul, k]
  simp [vecMul, dotProduct]
omit [IsSimple ℂ 𝔤] in
theorem sig {ν : 𝔤} (h : span_implies ν = ⊤) : ∃ σ : 𝔤 →ₗ⁅ℂ⁆ 𝔤, (∀ y, σ (σ y) = y) ∧ ∀ y, σ y = y ↔ y ∈ span_implies ((2 : ℂ)⁻¹ • ν) := by
  have l := fun c => Module.End.eigenspace_le_maxGenEigenspace (f := toEnd ℂ 𝔤 𝔤 ν) (μ := c)
  obtain ⟨σ, s, t⟩ := phi_involutive (a := ν) (.id ℂ) fun c y m n => by_contra fun q => n (((toEnd ℂ 𝔤 𝔤 ν).independent_maxGenEigenspace
    c).le_bot ⟨m, h.ge.trans (iSup_le fun k : ℤ => le_iSup₂_of_le (k : ℂ) (fun e => q ⟨k, e.symm⟩) (l k)) trivial⟩)
  have e : ∀ (k : ℤ) y, y ∈ (LieAlgebra.ad ℂ 𝔤 ((2 : ℂ)⁻¹ • ν)).eigenspace k ↔ y ∈ (toEnd ℂ 𝔤 𝔤 ν).eigenspace (2 * k : ℤ) := fun k y => by
    simp [inv_smul_eq_iff₀, smul_smul]
  refine ⟨σ, s, fun y => ⟨fun k => ?_, fun k => (iSup_le fun k y m => ?_ : span_implies _ ≤ σ.toLinearMap.eqLocus .id) k⟩⟩
  · have := h.ge.trans (iSup_le fun k y m => ?_ : span_implies ν ≤ (span_implies ((2 : ℂ)⁻¹ • ν)).comap (σ.toLinearMap + .id)) (Submodule.mem_top (x := y))
    · exact (Submodule.smul_mem_iff _ (two_ne_zero' ℂ)).1 (by simpa [k, two_smul] using this)
    change σ y + y ∈ span_implies _
    rw [t _ k rfl y (l _ m)]
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j ((e j y).2 m))) (Submodule.mem_iSup_of_mem j ((e j y).2 m))
    · simp [zpow_add₀, _root_.zpow_mul]
  · exact (t _ _ rfl y (l _ ((e k y).1 m))).trans (by simp [_root_.zpow_mul])
theorem eval2hom_surjective (product_height : m_property) (symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure : killing_form_subalgebra_property) {N} (h : positive_definite_form_structure b.A N) {d : ℂ} (d0 : d ≠ 0) (determinant_nat_abs : ∀ x x' p q, has_base_supp b x p → has_base_supp b x' q →
    killingForm ℂ 𝔤 x x' = N p q * d) (R : approximable_by_witness H 𝔲) (D : good_subalgebra_structure 𝔥 𝓜) (t : ∀ ν ∈ 𝓜, ∃ x : H, ∃ q, x.1 = ν ∧ has_base_supp b x q ∧ dominant_weight_condition b.A q)
    (m : μ ∈ 𝓜) (c : ∀ z : 𝔲, ⁅μ, ⁅μ, ⁅μ, z⁆⁆⁆ = ⁅μ, z⁆) (I : LieIdeal ℂ 𝔲) (a : y ∈ I) (a' : μ - y ∈ Iᶜ) (y0_in_domain_X : y ≠ 0) :
    ∃ n : ℚ, killingForm ℂ 𝔤 μ y = n * d ∧ 1 / 2 ≤ n ∧ (n ≤ 1 → ∀ z ∈ LieSubmodule.lieSpan ℂ 𝔲 {y}, ∃ h ∈ 𝔥, h - z ∈ Iᶜ) := by
  have := ideal_is_killing (I := I)
  obtain ⟨π, p1, p2⟩ := existence_of_commuting_projection I
  have D' := (symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure 𝔲 𝔥 𝓜 D).2.2 I π p2
  obtain ⟨_, r', -⟩ := symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure I _ _ D'
  obtain rfl : y = π μ := sub_eq_zero.1 (disjoint_complement_and_subgroup (sub_mem a (π μ).2) (by simpa using sub_mem (p1 μ) a'))
  have ac : ∀ (x : 𝔲) (z : I), ⁅x, z.1⁆ = ⁅(π x).1, z.1⁆ := fun x z => sub_eq_zero.1 ((sub_lie _ _ _).symm.trans
    ((lie_skew _ _).symm.trans (neg_eq_zero.2 (monotone_sub z.2 (p1 x)))))
  have pp : ∀ x z : 𝔲, ⁅(π x).1, z⁆ = π ⁅x, z⁆ := fun x z => by rw [← lie_skew, ac, lie_skew, π.map_lie]; rfl
  have two_pow_le_ack_three : ∀ x, π (π x) = π x := fun x => Subtype.ext (sub_eq_zero.1 (disjoint_complement_and_subgroup (sub_mem (π x).2 (π _).2) (p1 _))).symm
  have c' : ∀ z : 𝔲, ⁅(π μ).1, ⁅(π μ).1, ⁅(π μ).1, z⁆⁆⁆ = ⁅(π μ).1, z⁆ := fun z => by
    rw [pp μ z, pp, pp, π.map_lie, two_pow_le_ack_three, π.map_lie μ, two_pow_le_ack_three, ← π.map_lie, ← π.map_lie, c]
  obtain ⟨x, p, e, v, mp⟩ := t μ m
  have := b.isLieAbelian_cartan
  have eventually_vanishing_lift : (π μ).1.1 ∈ H := R.2.1 _ (π μ).1.2 fun s l => by
    have := pp μ ⟨s, l.1⟩
    rw [show ⁅μ, (⟨s, l.1⟩ : 𝔲)⁆ = 0 from Subtype.ext ((congrArg (⁅·, s⁆) e).symm.trans
      (congrArg Subtype.val (trivial_lie_zero H H x ⟨s, l.2⟩))), map_zero] at this
    exact congrArg Subtype.val this
  obtain ⟨δ, p', δ0, v'⟩ := proportional_entries_from (b := b) R eventually_vanishing_lift c'
  obtain ⟨J, _, B, w, W⟩ := exists_weight_data b
  have p0 : p ≠ 0 := fun z => y0_in_domain_X (by
    rw [show μ = 0 from Subtype.ext (e.symm.trans (congrArg Subtype.val (W.is_lift_unique fun i => by simp [v i, z]))), map_zero]; rfl)
  have hn : killingForm ℂ 𝔤 x (π μ).1.1 = (N p p' / δ : ℚ) * d := mul_left_cancel₀ (Int.cast_ne_zero.2 δ0) (by
    rw [← zsmul_eq_mul, ← map_zsmul, ← mul_assoc, Rat.cast_div, Rat.cast_intCast, mul_div_cancel₀ _ (Int.cast_ne_zero.2 δ0)]
    exact determinant_nat_abs _ _ _ _ v v')
  generalize N p p' / δ = n at hn
  have s : ∀ z : I, ⁅π μ, z⁆ = z ∨ ⁅π μ, z⁆ = -z → (z ≠ 0 → 1 / 2 ≤ n) ∧ (n ≤ 1 → z ∈ 𝔥.map π) := fun z k => by
    obtain ⟨ε, l, k⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ⁅ε • π μ, z⁆ = -z :=
      k.elim (fun k => ⟨-1, .inr rfl, by rw [neg_one_zsmul, neg_lie, k]⟩) fun k => ⟨1, .inl rfl, by rwa [one_zsmul]⟩
    have c'' : ∀ z : I, ⁅π μ, ⁅π μ, ⁅π μ, z⁆⁆⁆ = ⁅π μ, z⁆ := fun z => Subtype.ext (c' z)
    obtain ⟨V, K, _, _, _, _, _, B', w', o, g⟩ := weight_structure_existence b product_height (p := ε • p) ⟨smul_ne_zero (by omega) p0, h.sym.symm ▸ fun u a => by
      rcases l with rfl | rfl <;> simpa using mp u a⟩
    exact surjectivity_alpha g h d0 determinant_nat_abs (μ := ε • x) (x := ε • ⟨_, eventually_vanishing_lift⟩) (p' := ε • p') (fun i => by simp [v i]) (f := 𝔲.incl.comp I.incl)
      (Subtype.val_injective.comp Subtype.val_injective) D' r' (Set.forall_mem_image.2 fun ν k => let ⟨x, q, u, s, t⟩ := t ν k
        ⟨x, q, s, t, fun y => u ▸ congrArg Subtype.val (ac ν y)⟩) (zsmul_mem (D'.mem ⟨μ, m, rfl⟩) ε)
      (fun z => by rcases l with rfl | rfl <;> simp only [one_zsmul, neg_one_zsmul, neg_lie, lie_neg, neg_neg, c''])
      rfl (fun z => by rw [AddSubgroupClass.coe_zsmul, zsmul_lie, zsmul_lie, map_zsmul, e]; exact congrArg (ε • ·.1) (ac μ z)) δ0
      (fun i => by rw [smul_comm, map_zsmul, v']; simp) (by rcases l with rfl | rfl <;> simp [hn]) k
  have s' : ∀ z : 𝔲, ⁅(π μ).1, z⁆ = z ∨ ⁅(π μ).1, z⁆ = -z → ⁅π μ, π z⁆ = π z ∨ ⁅π μ, π z⁆ = -π z := fun z k => by
    rw [← two_pow_le_ack_three μ, ← π.map_lie, ← map_neg]; exact k.imp (congrArg π) (congrArg π)
  refine ⟨n, e ▸ hn, by_contra fun q => y0_in_domain_X (congrArg Subtype.val ((two_pow_le_ack_three μ).symm.trans (gen (𝔥 := (⊥ : LieSubalgebra ℂ I).comap π) c'
    (fun z k => by_contra fun o => q ((s _ (s' z k)).1 o)) _ (LieSubmodule.subset_lieSpan rfl)))), fun l z k =>
    (gen (𝔥 := (𝔥.map π).comap π) c' (fun z k => (s _ (s' z k)).2 l) z k).imp fun g o => ⟨o.1, ?_⟩⟩
  simpa [show π g = π z from o.2] using p1 (g - z)

theorem modular_solution_lifts_to_main_implication (t_is_divisible_by_p : ring_closure_property) (main_composite_vanishing_transfer : killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms) : main_implication_chain_1_lie_adjoint_and_bilinear_forms := fun _ symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure _ gaussian_sum_modulus product_height 𝔤 _ _ _ _ H r b 𝔲 𝔥 𝓜 _ D R _ hM nb ih => by
  have combined_gauge_map : ∀ I : LieIdeal ℂ 𝔲, (∀ μ ∈ 𝓜, μ ∈ I) → I = ⊤ := fun I k => eq_top_iff.2 (D.gen.ge.trans (LieSubmodule.lieSpan_le.2 k))
  obtain z | ⟨μ₀, m₀, n₀⟩ : (∀ μ ∈ 𝓜, μ = 0) ∨ ∃ μ ∈ 𝓜, μ ≠ 0 := by grind
  · exact .inr fun a _ x m => by rw [show x = 0 from congrArg Subtype.val ((combined_gauge_map ⊥ z).ge (LieSubmodule.mem_top ⟨x, m⟩) :), zero_lie]
  obtain ⟨_, r', -⟩ := symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure 𝔲 𝔥 𝓜 D
  obtain ⟨J, _, B, w, W⟩ := exists_weight_data b
  choose p p1 p2 using fun x : 𝓜 => local_chart_independence_structure.min (b' := b) (f := LieHom.id) (z := ⟨x.1, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2
  have p0 : p ⟨μ₀, m₀⟩ ≠ 0 := fun e => n₀ (Subtype.ext (congrArg (fun t : H => t.1) (W.is_lift_unique fun i =>
    (p1 ⟨μ₀, m₀⟩ i).trans (by simp [e]))))
  have c : ∀ μ ∈ 𝓜, ∀ z : 𝔲, ⁅μ, ⁅μ, ⁅μ, z⁆⁆⁆ = ⁅μ, z⁆ := fun μ m z => Subtype.ext
    (LinearMap.congr_fun ((pow_three _).symm.trans (hM μ m).2) z.1)
  by_cases le_add_dup : Ab b.A (Set.range p)
  · obtain ⟨ϖ, k, t⟩ := le_add_dup
    obtain ⟨V, K, _, _, _, _, _, B', w', o, g⟩ := weight_structure_existence b product_height k
    exact .inr fun a e x m => bracket_vanishing_extension (f := 𝔲.incl) g k.1 D (fun ν l => ⟨_, _, rfl, p1 ⟨ν, l⟩, t _ ⟨_, rfl⟩⟩) e ⟨x, m⟩
  have ty' := (gaussian_sum_modulus _ _ _ (base_supp_surjective b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left le_add_dup
  have T := transfer_relation_c ty'
  obtain ⟨N, h⟩ := exists_positive_definite_form (base_supp_surjective b) T.1
  obtain ⟨d, d0, determinant_nat_abs⟩ := killing_form_matrix_proportionality h (T.2.1.choose 0)
  have s := fun μ m y => eval2hom_surjective (y := y) product_height symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure h d0 determinant_nat_abs R D (fun ν l => ⟨_, _, rfl, p1 ⟨ν, l⟩, p2 _⟩) m (c μ m)
  have no : ¬ ∃ y ϖ, b.A *ᵥ y = (2 : ℤ) • ϖ ∧ y ⬝ᵥ ϖ = 2 := fun ⟨y, ϖ, e, e'⟩ => by
    have u := h.scaling_factor_existence y ϖ
    rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
    replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
    refine le_add_dup ⟨ϖ, ⟨fun z => by simp [z] at u, T.1.symm ▸ h.mu_is (u.trans_lt one_lt_two)⟩, Set.forall_mem_range.2 fun x =>
      by_contra fun t => ?_⟩
    have k := determinant_nat_abs _ _ _ _ (p1 x) (p1 x)
    rw [h.bound_scaled_by_degree u (p2 x) t] at k
    have x0 : x.1 ≠ 0 := fun z => d0 (by simpa [z] using k.symm)
    obtain ⟨n, n1, -, shift_two⟩ := s x x.2 x ⊤ trivial (by simp) x0
    exact x0 ((nb _ fun z l => (shift_two (Rat.cast_injective (mul_right_cancel₀ d0 (n1.symm.trans k))).le z l).elim fun g o =>
      sub_eq_zero.1 (disjoint_complement_and_subgroup (I := ⊤) trivial o.2) ▸ o.1).le (LieSubmodule.subset_lieSpan rfl))
  have E := (or_assoc.2 ty').resolve_right fun k => no (cartan_matrix_vector_decomposition k.1 k.2)
  obtain ⟨I, ia, -⟩ := (eq_bot_or_exists_atom_le (⊤ : LieIdeal ℂ 𝔲)).resolve_left fun e => n₀ (e.le trivial)
  by_cases it : I = ⊤
  · have submatrix_2 : IsSimple ℂ 𝔲 := ⟨fun K => it ▸ ia.le_iff.1 (le_top.trans it.ge), fun k => n₀ (cast_vec_int_to_rat (k.1 _))⟩
    have nd : ∃ μ ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔲, μ ≠ 0 := ⟨_, ⟨p2 _, μ₀, ⟨μ₀.2, (hM _ m₀).1⟩, fun i => (b.baseSupp_apply_smul_e i
      ⟨_, (hM _ m₀).1⟩).symm.trans (by rw [p1 ⟨μ₀, m₀⟩, Int.cast_smul_eq_zsmul])⟩, p0⟩
    refine (em' (H ≤ 𝔲.normalizer)).imp (LT.R.e6_e7_normalizer_rank_bound_root_system_killing_form 𝔤 H r b 𝔲 E R submatrix_2 nd) fun k a e x m => ?_
    obtain k | ⟨ν, -, k, l⟩ := t_is_divisible_by_p 𝔤 H r b 𝔲 E R submatrix_2 nd k
    · have := k (⨅ x ∈ 𝔥, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x.1)) (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x))
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ad_apply, SetLike.le_def] at this
      exact this (fun z u a v y l => by rw [leibniz_lie, u _ y.2, v y l]; simp) (fun a u z v n s t => ih z v n s a t u x m) e
    obtain ⟨σ, s0, s1⟩ := sig k
    simp only [l] at s1
    exact sym (f := 𝔲.incl) Subtype.val_injective D r' s0 (fun u => (s1 _).2 (Submodule.mem_sup_left u.2)) (fun y k =>
      let ⟨u, a, z, c, e⟩ := Submodule.mem_sup.1 ((s1 y).1 k); ⟨⟨u, a⟩, fun t => by
        rw [← lie_skew, ← e]; exact neg_eq_zero.2 ((congrArg _ (add_sub_cancel_left u z)).trans (c t))⟩) (D.mem m₀) n₀ e ⟨x, m⟩
  exfalso
  obtain ⟨μ, m, u, v⟩ : ∃ μ ∈ 𝓜, μ ∉ I ∧ μ ∉ Iᶜ := by_contra fun q => by
    obtain ⟨μ, m, u⟩ : ∃ μ ∈ 𝓜, μ ∉ I := by_contra fun z => it (combined_gauge_map _ (by simpa using z))
    obtain ⟨ν, l, v⟩ : ∃ μ ∈ 𝓜, μ ∉ Iᶜ := by_contra fun z => ia.1 (compl_eq_top.1 (combined_gauge_map _ (by simpa using z)))
    have := ideal_is_killing (I := I)
    exact (main_composite_vanishing_transfer 𝔤 H r b E _ (hM μ m).1 _ (hM ν l).1 (hM μ m).2 (hM ν l).2 (weight_equiv_negation (f := 𝔲.incl.comp I.incl) (fun z =>
      congrArg Subtype.val ((lie_skew μ z.1).symm.trans (neg_eq_zero.2 (monotone_sub z.2 (by_contra fun t => q ⟨μ, m, u, t⟩)))))
      ⟨ν, by_contra fun t => q ⟨ν, l, t, v⟩⟩)).elim (fun z => u ((Subtype.ext z : μ = 0) ▸ zero_mem I))
      fun z => v ((Subtype.ext z : ν = 0) ▸ zero_mem _)
  obtain ⟨y, a, a'⟩ := c_vertex_element I μ
  have y0_in_domain_X : y ≠ 0 := fun z => v (by simpa [z] using a')
  have one_le_y_x : μ - y ≠ 0 := fun z => u (sub_eq_zero.1 z ▸ a)
  obtain ⟨n, n1, shift_two, degree_triple⟩ := s μ m y I a a' y0_in_domain_X
  obtain ⟨n', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := s μ m _ Iᶜ a' (by simpa using a) one_le_y_x
  have e : n + n' = N (p ⟨μ, m⟩) (p ⟨μ, m⟩) := Rat.cast_injective (α := ℂ) (mul_right_cancel₀ d0 (by
    rw [← determinant_nat_abs _ _ _ _ (p1 _) (p1 _), Rat.cast_add, add_mul, ← n1, ← matrix_right_inverse]; simp))
  have l := h.swap_limit (T.2.2.2.resolve_left no).2.1 (p2 ⟨μ, m⟩)
  push_cast at l
  replace l : n + n' ≤ 3 / 2 := l.elim (fun l => by linarith) fun l => by linarith [l.2]
  have sp : ∀ {K : LieIdeal ℂ 𝔲} {y}, y ∈ K → LieSubmodule.lieSpan ℂ 𝔲 {y} ≤ K := fun k =>
    LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 k)
  exact one_le_y_x (intersection_ideal_complement_trivial r' nb (sp a') (fun z k => degree_triple (by linarith) z (((ia.le_iff.1 (sp a)).resolve_left fun e => y0_in_domain_X (e.le
    (LieSubmodule.subset_lieSpan rfl))).ge k)) (by simpa only [compl_compl] using unit_shift_lemma (by linarith)) (LieSubmodule.subset_lieSpan rfl))
theorem main_implication_chain_conclusion_weight_structure_and_root_decomposition : main_implication_chain_1_lie_adjoint_and_bilinear_forms := modular_solution_lifts_to_main_implication LT.R.chain_of_implications_quadratic_bound LT.R.killing_form_nilpotent_trichotomy_root_system_killing_form

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.X
