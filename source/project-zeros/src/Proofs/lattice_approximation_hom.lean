module

public import Proofs.submodule_relation_props
public import Proofs.lipschitz_valuation_extension

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open valued_lattice matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
open OrderDual (ofDual toDual)
universe u

@[reducible] private def negation_instance (L : Type*) [Lattice L] [valued_lattice L] : valued_lattice Lᵒᵈ where
  val a := -val (ofDual a)
  val_add_modular a b := by
    rw [← neg_add, ← neg_add, ← valued_lattice.val_add_modular (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (valued_lattice.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := valued_lattice.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := valued_lattice.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L'] {P : L → L' → Prop}

theorem exists_approximating_element (iso : ∀ {a a' b b'}, P a a' → P b b' → D1_lt_d a' b' = D1_lt_d a b)
    (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → D1_lt_d c x' ≤ D1_lt_d a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => D1_lt_d a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valued_lattice.dist_nonneg_modular_lattice_metric _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := valued_lattice.phi_limit_full b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [valued_lattice.edist_triangle_inequality (b m) a (b n), valued_lattice.dist_comm_modular_lattice_metric_3 (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => D1_lt_d (b' n) c + D1_lt_d a (b n) + D1_lt_d a x)
    (by simpa using (hc.add hda).add_const (D1_lt_d a x)) fun n => ?_⟩
  linarith [valued_lattice.edist_triangle_inequality c (b' n) x', valued_lattice.edist_triangle_inequality (b n) a x, valued_lattice.dist_comm_modular_lattice_metric_3 c (b' n),
    valued_lattice.dist_comm_modular_lattice_metric_3 (b n) a, iso (hP n) hx]

theorem lattice_hom_from_dense_relation (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := negation_instance L
  let _ := negation_instance L'
  obtain ⟨f, hfP, hfv, hypothesis_arg_4⟩ := valued_lattice.base_change_nonempty (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => hypothesis_arg_4 (toDual a) (toDual b)⟩
  have boolean_component_weight : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => valued_lattice.antisymmetry_of_val
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), boolean_component_weight⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [valued_lattice.val_add_modular (g a) (g b), valued_lattice.val_add_modular a b, boolean_component_weight a, boolean_component_weight b, boolean_component_weight (a ⊔ b), boolean_component_weight (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : finite_strict_complete_distance.{u} R}

theorem rank_complement_identity {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    is_pow_of_succ (B.preimage_2 t : N.Sub ι) =
      is_pow_of_succ (⊤ : N.Sub ι) + is_pow_of_succ B - is_pow_of_succ ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := finite_strict_complete_distance.rank_map_decomposition t (B.preimage_2 t : N.Sub ι)
  have h2 := finite_strict_complete_distance.rank_map_decomposition t (⊤ : N.Sub ι)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_of_le_right (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation ((⊤ : N.Sub ι).map t) B]

theorem natural_transform_from_dense_relation {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (card_eq_of_equiv_x : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → is_pow_of_succ A' = is_pow_of_succ A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ epsilon_closure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4, preserves_length χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, boolean_component_weight⟩ := lattice_hom_from_dense_relation (P := P ι) (fun h => by simpa [val_unfold] using card_eq_of_equiv_x h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), valued_complete_lattice.nonpositive_implies_bot ((boolean_component_weight ⊥).trans ((val_unfold _).trans finite_strict_complete_distance.rank_bot_zero)).le⟩,
      hP, boolean_component_weight⟩
  choose F hP boolean_component_weight using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, is_pow_of_succ (F ι A) = is_pow_of_succ A := fun ι _ A => by
    simpa [val_unfold] using boolean_component_weight ι A
  have is_unit_preserved_under_ring_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => valued_lattice.continuous_extension_uniqueness (dense _)
    (fun A B => (valued_lattice.sub_map_inequality (OrderHomClass.mono _) (boolean_component_weight _) _ _).trans (finite_strict_complete_distance.relation_measure_map_le t A B))
    (fun A B => (finite_strict_complete_distance.relation_measure_map_le t _ _).trans (valued_lattice.sub_map_inequality (OrderHomClass.mono _) (boolean_component_weight _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.preimage_2 t) = (F κ B).preimage_2 t := fun t B => by
    refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 ((matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_le_preimage_map t _).trans ?_) (le_of_eq ?_)
    · rw [← is_unit_preserved_under_ring_map]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t (OrderHomClass.mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le t B))
    · rw [hlg, rank_complement_identity, rank_complement_identity, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, is_unit_preserved_under_ring_map,
      TopHomClass.map_top]
  exact ⟨⟨F, is_unit_preserved_under_ring_map, hcomap⟩, hlg, hP⟩

end entropy_decomposition_determinant.galois_correspondence_rank
