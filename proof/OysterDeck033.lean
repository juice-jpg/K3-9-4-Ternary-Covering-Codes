import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck033OKc4752 : Span terminate 4752 4776:=spanProof terminate 4752 24 (by decide +kernel)
theorem OysterDeck033OKc4776 : Span terminate 4776 4800:=spanProof terminate 4776 24 (by decide +kernel)
theorem OysterDeck033OKc4800 : Span terminate 4800 4824:=spanProof terminate 4800 24 (by decide +kernel)
theorem OysterDeck033OKc4824 : Span terminate 4824 4848:=spanProof terminate 4824 24 (by decide +kernel)
theorem OysterDeck033OKc4848 : Span terminate 4848 4872:=spanProof terminate 4848 24 (by decide +kernel)
theorem OysterDeck033OKc4872 : Span terminate 4872 4896:=spanProof terminate 4872 24 (by decide +kernel)
theorem OysterDeck033OK : Span terminate 4752 4896:=(spanJoin (spanJoin OysterDeck033OKc4752 (spanJoin OysterDeck033OKc4776 OysterDeck033OKc4800)) (spanJoin OysterDeck033OKc4824 (spanJoin OysterDeck033OKc4848 OysterDeck033OKc4872)))
end K3.Oyster
