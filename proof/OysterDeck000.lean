import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck000OKc0 : Span terminate 0 24:=spanProof terminate 0 24 (by decide +kernel)
theorem OysterDeck000OKc24 : Span terminate 24 48:=spanProof terminate 24 24 (by decide +kernel)
theorem OysterDeck000OKc48 : Span terminate 48 72:=spanProof terminate 48 24 (by decide +kernel)
theorem OysterDeck000OKc72 : Span terminate 72 96:=spanProof terminate 72 24 (by decide +kernel)
theorem OysterDeck000OKc96 : Span terminate 96 120:=spanProof terminate 96 24 (by decide +kernel)
theorem OysterDeck000OKc120 : Span terminate 120 144:=spanProof terminate 120 24 (by decide +kernel)
theorem OysterDeck000OK : Span terminate 0 144:=(spanJoin (spanJoin OysterDeck000OKc0 (spanJoin OysterDeck000OKc24 OysterDeck000OKc48)) (spanJoin OysterDeck000OKc72 (spanJoin OysterDeck000OKc96 OysterDeck000OKc120)))
end K3.Oyster
