import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

namespace galois_fixed_field

variable {k : Type} [Field k]

lemma galois_elem_fixes_algebraic {s : Set (integral_span k)} {g : integral_span k ≃ₐ[k] integral_span k} (hg : g ∈ galois_group_fixing_set s) :
    g (block_to_move k) = block_to_move k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [galois_group_fixing_set, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma galois_fixes_adjoin_galois_fixed_field {u : integral_span k} {g : integral_span k ≃ₐ[k] integral_span k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : integral_span k →ₐ[k] integral_span k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma alg_hom_maps_into_submodule {u : integral_span k} {g : integral_span k ≃ₐ[k] integral_span k} (hu : g u = u) {x : integral_span k}
    (hx : x ∈ padic_integral_closure u) : g x ∈ padic_integral_closure u := by
  let g' : integral_span k →ₐ[Algebra.adjoin k {u}] integral_span k :=
    { (g : integral_span k →+* integral_span k) with commutes' := fun a => galois_fixes_adjoin_galois_fixed_field hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma galois_fixes_special_element {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) {g : integral_span k ≃ₐ[k] integral_span k}
    (ht : g (block_to_move k) = block_to_move k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma valuation_subring_localization_agreement {u : integral_span k} (P : Ideal (padic_integral_closure u)) [P.IsMaximal]
    {O : ValuationSubring (integral_span k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : padic_integral_closure u, b ∉ P ∧ x * b = a) ∧
      ∀ x : padic_integral_closure u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : integral_span k ≃ₐ[k] integral_span k} (hg : ∀ x ∈ padic_integral_closure u, g x ∈ padic_integral_closure u)
    (integer_primitive : ∀ x : padic_integral_closure u, (⟨g x, hg x x.2⟩ : padic_integral_closure u) - x ∈ P) : congruent_mod_lattice_matrix_quadratic_forms_2 O g id := by
  have hunit : ∀ c : padic_integral_closure u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : padic_integral_closure u := ⟨g a, hg a a.2⟩ with hga
  set gb : padic_integral_closure u := ⟨g b, hg b b.2⟩ with h_gb_prop
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (integer_primitive b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (integer_primitive a)) (P.mul_mem_left _ (integer_primitive b))
  have boolean_component_weight := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have H_product_rule : (g x - id x) * (gb * b : padic_integral_closure u).1 = (ga * b - a * gb : padic_integral_closure u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have h_place_height_2 : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← H_product_rule, map_mul, hunit _ h_place_height_2, mul_one] at boolean_component_weight
  exact boolean_component_weight


variable {p : ℕ} {s : Set (integral_span k)}

abbrev fixed_field_of_character_galois_fixed_field (χ : galois_group_fixing_set s →* Multiplicative (ZMod p)) : IntermediateField k (integral_span k) :=
  IntermediateField.fixedField (χ.ker.map (galois_group_fixing_set s).subtype)

lemma mem_fixed_field_of_character_iff {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {x : integral_span k} :
    x ∈ fixed_field_of_character_galois_fixed_field χ ↔ ∀ n : galois_group_fixing_set s, χ n = 1 → n.1 x = x := by
  simp only [fixed_field_of_character_galois_fixed_field, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma mem_fixed_field_of_full_invariance {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {x : integral_span k}
    (h : ∀ g : galois_group_fixing_set s, g.1 x = x) : x ∈ fixed_field_of_character_galois_fixed_field χ :=
  mem_fixed_field_of_character_iff.mpr fun n _ => h n

lemma galois_action_fixes_rational_functions (g : galois_group_fixing_set s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (integral_span k) r) = algebraMap (RatFunc k) (integral_span k) r := by
  let φ : Polynomial k →ₐ[k] integral_span k := (IsScalarTower.toAlgHom k (RatFunc k) (integral_span k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : integral_span k →ₐ[k] integral_span k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (galois_elem_fixes_algebraic g.2).1
    simpa [φ, block_to_move, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma fixed_field_is_galois_galois_fixed_field [Fact p.Prime] [CharP k p] (χ : galois_group_fixing_set s →* Multiplicative (ZMod p)) :
    IsGalois (fixed_field_of_character_galois_fixed_field χ) (integral_span k) := by
  have : CharP (integral_span k) p := charP_of_injective_algebraMap (algebraMap k (integral_span k)).injective p
  have : CharP (fixed_field_of_character_galois_fixed_field χ) p := charP_of_injective_algebraMap (algebraMap k (fixed_field_of_character_galois_fixed_field χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_trace_hyp : PerfectRing (fixed_field_of_character_galois_fixed_field χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : integral_span k) hp
    have hyL : y ∈ fixed_field_of_character_galois_fixed_field χ := mem_fixed_field_of_character_iff.mpr fun n hn => by
      apply frobenius_inj (integral_span k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact mem_fixed_field_of_character_iff.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (fixed_field_of_character_galois_fixed_field χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (fixed_field_of_character_galois_fixed_field χ) (integral_span k) := by
    constructor
    intro x
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* fixed_field_of_character_galois_fixed_field χ := (algebraMap (RatFunc k) (integral_span k)).codRestrict (fixed_field_of_character_galois_fixed_field χ)
      (fun r => mem_fixed_field_of_full_invariance fun g => galois_action_fixes_rational_functions g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr rational_in_zmultiples_implies_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (fixed_field_of_character_galois_fixed_field χ) (integral_span k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} :
    (integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k) →* galois_group_fixing_set s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [galois_group_fixing_set, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ fixed_field_of_character_galois_fixed_field χ := mem_fixed_field_of_full_invariance fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (galois_elem_fixes_algebraic g.2).1
        · exact (galois_elem_fixes_algebraic g.2).2.1 x hx
      · exact (galois_elem_fixes_algebraic g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma galois_aut_extends_to_group_element [Fact p.Prime] [CharP k p] {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)}
    (hunr : ramification_character_condition χ) (σ : integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k) :
    ∃ n : galois_group_fixing_set s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := fixed_field_is_galois_galois_fixed_field χ
  obtain ⟨s', h_unr_witness, hs'⟩ := hunr.1
  let N' : Subgroup (integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (fixed_field_of_character_galois_fixed_field χ) (IntermediateField.adjoin (fixed_field_of_character_galois_fixed_field χ) s') := by
    have : Finite s' := h_unr_witness.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (fixed_field_of_character_galois_fixed_field χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ fixed_field_of_character_galois_fixed_field χ := mem_fixed_field_of_character_iff.mpr fun n hn => by
      let frame_transcendence_iso : integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => mem_fixed_field_of_character_iff.mp c.2 n hn)
      have e : toG frame_transcendence_iso = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : frame_transcendence_iso ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx frame_transcendence_iso this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def tau_power_action (τ : galois_group_fixing_set s) (z : integral_span k) (a : ZMod p) : integral_span k := (τ ^ a.val : galois_group_fixing_set s).1 z

lemma base_tag_true [Fact p.Prime] {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {τ : galois_group_fixing_set s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : integral_span k} (hz : z ∈ fixed_field_of_character_galois_fixed_field χ) (g : galois_group_fixing_set s) :
    g.1 z = tau_power_action τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have boolean_component_weight : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, boolean_component_weight, inv_mul_cancel]
  have h1 := mem_fixed_field_of_character_iff.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma tau_power_action_shift [Fact p.Prime] {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {τ : galois_group_fixing_set s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : integral_span k} (hz : z ∈ fixed_field_of_character_galois_fixed_field χ) (g : galois_group_fixing_set s)
    (a : ZMod p) : g.1 (tau_power_action τ z a) = tau_power_action τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := base_tag_true hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [tau_power_action, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def orbit_sum_ring_hom {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) (τ : galois_group_fixing_set s) (a : ZMod p) :
    padic_integral_closure u →+* padic_integral_closure u where
  toFun x := ⟨tau_power_action τ x.1 a, alg_hom_maps_into_submodule (galois_fixes_special_element hu (galois_elem_fixes_algebraic (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [tau_power_action])
  map_mul' x y := Subtype.ext (by simp [tau_power_action])
  map_zero' := Subtype.ext (by simp [tau_power_action])
  map_add' x y := Subtype.ext (by simp [tau_power_action])

def inv_2 (s : Set (integral_span k)) {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (padic_integral_closure u) where
  carrier := {x | ∀ g : galois_group_fixing_set s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := galois_fixes_adjoin_galois_fixed_field (galois_fixes_special_element hu (galois_elem_fixes_algebraic g.2).1) a

def orbit_sum_ideal [Fact p.Prime] {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹)
    (χ : galois_group_fixing_set s →* Multiplicative (ZMod p))
    (τ : galois_group_fixing_set s) : Ideal (inv_2 s hu) where
  carrier := {r | ∃ z : padic_integral_closure u, z.1 ∈ fixed_field_of_character_galois_fixed_field χ ∧ ∑ b : ZMod p, orbit_sum_ring_hom hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (mem_fixed_field_of_full_invariance c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, orbit_sum_ring_hom hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma orbit_sum_not_in_maximal_ideal (hconj : twist_data) (hloc : valuation_ring_maximal_ideal_property) [Fact p.Prime] [CharP k p]
    {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹)
    (hunr : ramification_character_condition χ) {τ : galois_group_fixing_set s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (padic_integral_closure u)) [P.IsMaximal]
    (hP : ∀ z : padic_integral_closure u, z.1 ∈ fixed_field_of_character_galois_fixed_field χ → ∑ b : ZMod p, orbit_sum_ring_hom hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have h_galois_action_2 : ∀ g : integral_span k ≃ₐ[k] integral_span k, g ∈ galois_group_fixing_set s → ∀ x ∈ padic_integral_closure u,
      g x ∈ padic_integral_closure u := fun g hg x hx => alg_hom_maps_into_submodule (galois_fixes_special_element hu (galois_elem_fixes_algebraic hg).1) hx
  have h1P : (1 : padic_integral_closure u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : padic_integral_closure u, x.1 ∈ fixed_field_of_character_galois_fixed_field χ → orbit_sum_ring_hom hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := fixed_field_is_galois_galois_fixed_field (s := s) χ
    let ι : (padic_integral_closure u).toSubring →+* padic_integral_closure u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (padic_integral_closure u ⧸ P) := Ideal.Quotient.field P
    let e : (padic_integral_closure u).toSubring →+* padic_integral_closure u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (padic_integral_closure u).toSubring →+* padic_integral_closure u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((orbit_sum_ring_hom hu τ a).comp ι)
    have h_homogeneous_2 : block_to_move k ∈ fixed_field_of_character_galois_fixed_field χ := mem_fixed_field_of_full_invariance fun g => (galois_elem_fixes_algebraic g.2).1
    have hh : ∀ σ : integral_span k ≃ₐ[fixed_field_of_character_galois_fixed_field χ] integral_span k, ∀ x ∈ (padic_integral_closure u).toSubring,
        σ x ∈ (padic_integral_closure u).toSubring :=
      fun σ x hx => alg_hom_maps_into_submodule (g := σ.restrictScalars k) (galois_fixes_special_element hu (σ.commutes ⟨block_to_move k, h_homogeneous_2⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (fixed_field_of_character_galois_fixed_field χ) (integral_span k) (padic_integral_closure u ⧸ P) (padic_integral_closure u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ fixed_field_of_character_galois_fixed_field χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, h_sigma_bound⟩ := galois_aut_extends_to_group_element hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : galois_group_fixing_set s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have has_retraction := h_galois_action_2 ρ.1 ρ.2
    have h_rho_bound : ∀ x : padic_integral_closure u, (⟨ρ.1 x, has_retraction x x.2⟩ : padic_integral_closure u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : galois_group_fixing_set s).1 x.1 ∈ padic_integral_closure u := h_galois_action_2 _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : orbit_sum_ring_hom hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, has_retraction x x.2⟩ :=
        Subtype.ext (by simp only [orbit_sum_ring_hom, tau_power_action, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : galois_group_fixing_set s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← h_sigma_bound, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : orbit_sum_ring_hom hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : galois_group_fixing_set s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := valuation_subring_localization_agreement P hO (g := ρ.1) has_retraction h_rho_bound
    have root_string_ratio_bound : ∀ c : k, algebraMap k (integral_span k) c ∈ padic_integral_closure u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (integral_span k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, root_string_ratio_bound c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : padic_integral_closure u, x.1 ∈ fixed_field_of_character_galois_fixed_field χ ∧ (a ≠ 0 → orbit_sum_ring_hom hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra kernel_nonzero
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact kernel_nonzero ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c is_algebraic_adjoin next_witness using fun a => hres (orbit_sum_ring_hom hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : padic_integral_closure u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have tsum_const_eq : ∀ a b : ZMod p, orbit_sum_ring_hom hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((galois_elem_fixes_algebraic (τ ^ b.val).2).2.2 _ (is_algebraic_adjoin a))
    have supported_by_k : ∀ a, (c a).1 ∈ fixed_field_of_character_galois_fixed_field χ := fun a => mem_fixed_field_of_full_invariance fun g => (galois_elem_fixes_algebraic g.2).2.2 _ (is_algebraic_adjoin a)
    have z_not_in_lattice : z.1 ∈ fixed_field_of_character_galois_fixed_field χ := by
      have coordinate_satisfies_H : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (padic_integral_closure u).val (fun a => x a - c a) _
      rw [coordinate_satisfies_H]
      exact prod_mem fun a _ => sub_mem (hxL a) (supported_by_k a)
    have hsum := hP z z_not_in_lattice
    have log_height_bound_2 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), orbit_sum_ring_hom hu τ b z ∈ P := by
      intro b hb
      have ht : orbit_sum_ring_hom hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (orbit_sum_ring_hom hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (orbit_sum_ring_hom hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show orbit_sum_ring_hom hu τ b (x a - c a) = _
            rw [RingHom.map_sub, tsum_const_eq])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (next_witness b)
    have h0 : orbit_sum_ring_hom hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : galois_group_fixing_set s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have element_in_b : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ log_height_bound_2)
      rwa [add_sub_cancel_right] at this
    rw [hz] at element_in_b
    obtain ⟨a, ha, h_in_annihilator⟩ := Ideal.IsPrime.prod_mem_iff.mp element_in_b
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (next_witness a) h_in_annihilator
    rwa [sub_sub_sub_cancel_right] at this

lemma exists_fixed_field_element_with_unit_orbit_sum (hconj : twist_data) (hloc : valuation_ring_maximal_ideal_property) [Fact p.Prime] [CharP k p]
    {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹)
    (hunr : ramification_character_condition χ) {τ : galois_group_fixing_set s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ padic_integral_closure u, z ∈ fixed_field_of_character_galois_fixed_field χ ∧ ∑ a : ZMod p, tau_power_action τ z a = 1 := by
  by_contra kernel_nonzero
  have h1 : (1 : inv_2 s hu) ∉ orbit_sum_ideal hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : padic_integral_closure u, z.1 ∈ fixed_field_of_character_galois_fixed_field χ ∧
        ∑ b : ZMod p, orbit_sum_ring_hom hu τ b z = (1 : inv_2 s hu).1 := h
    refine kernel_nonzero ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [orbit_sum_ring_hom] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (inv_2 s hu) (padic_integral_closure u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (inv_2 s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, p_eq_maximal_ideal⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : padic_integral_closure u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine orbit_sum_not_in_maximal_ideal hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : galois_group_fixing_set s,
      g.1 (∑ b : ZMod p, orbit_sum_ring_hom hu τ b z).1 = (∑ b : ZMod p, orbit_sum_ring_hom hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, orbit_sum_ring_hom hu τ b z).1 = ∑ b : ZMod p, tau_power_action τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [tau_power_action_shift hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, orbit_sum_ring_hom hu τ b z, hr⟩ : inv_2 s hu) ∈ orbit_sum_ideal hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← p_eq_maximal_ideal] at this
  exact this

lemma brumer_rattaj_main_estimate (hconj : twist_data) (hloc : valuation_ring_maximal_ideal_property) [Fact p.Prime] [CharP k p]
    {χ : galois_group_fixing_set s →* Multiplicative (ZMod p)} {u : integral_span k} (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹)
    (hunr : ramification_character_condition χ) :
    ∃ y ∈ padic_integral_closure u, ∀ σ : galois_group_fixing_set s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (integral_span k) p := charP_of_injective_algebraMap (algebraMap k (integral_span k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases posDef_trivial_identity : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [posDef_trivial_identity σ]⟩
  simp only [not_forall] at posDef_trivial_identity
  obtain ⟨g_at_base, hg0⟩ := posDef_trivial_identity
  have ha : Multiplicative.toAdd (χ g_at_base) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨g_at_base ^ (Multiplicative.toAdd (χ g_at_base))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ g_at_base))⁻¹.val • Multiplicative.toAdd (χ g_at_base)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, h_witness_4, z_not_in_lattice, hT⟩ := exists_fixed_field_element_with_unit_orbit_sum hconj hloc hu hunr hτ
  let c : ZMod p →+* integral_span k := ZMod.castHom dvd_rfl (integral_span k)
  refine ⟨-∑ a : ZMod p, c a * tau_power_action τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact alg_hom_maps_into_submodule (galois_fixes_special_element hu (galois_elem_fixes_algebraic (τ ^ a.val).2).1) h_witness_4
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, tau_power_action_shift hτ z_not_in_lattice]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have hasFDeriv_re_of_hasDerivAt : ∑ a : ZMod p, c a * tau_power_action τ z (j + a) = ∑ b : ZMod p, c (b - j) * tau_power_action τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [hasFDeriv_re_of_hasDerivAt, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end galois_fixed_field

theorem galois_fixed_field : implication_galois_valuation_to_character := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact galois_fixed_field.brumer_rattaj_main_estimate hconj hloc hu hunr

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
